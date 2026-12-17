"""Stripe automated payments for Rescue Now + SiteShield (test-mode safe).

Design (Mario, 15 Dec 2026): £0 upfront, variable exact-amount charging.

Rescue Now flow
---------------
1. Quote is computed by main.compute_quote (exact pence, 75/25 split).
2. Dispatch creates a Stripe Checkout Session for that exact amount with
   ``payment_intent_data.capture_method = "manual"`` — the customer's card
   is *authorised* (pre-authorisation hold), not charged.
   Card-not-present holds last ~7 days (Visa merchant-initiated ~4d18h),
   so planned jobs are authorised inside that window, not at booking
   weeks ahead.
3. Outcome decides capture (partial capture releases the remainder):
     completed             -> capture full authorised amount
     cancelled_en_route    -> capture cancellation fee (£25 / £20)
     attended_misdescribed -> capture attendance fee  (£90 / £65)
     cancelled_free        -> cancel the PaymentIntent (hold released, £0)
4. Operator 75% is paid weekly by free Faster Payment from Monzo Business
   (phase 1). Stripe Connect Express destination charges are phase 2:
   they add £2/active account/month + 0.25% of payout volume + 10p/payout,
   so they only win once manual payout admin costs more than that.

SiteShield flow
---------------
Stripe Billing subscription via Checkout (mode=subscription),
£49/site/month founding price, 28-day free trial (4 free weeks).
Billing fee 0.7% of subscription volume on top of card fees.

Safety gates
------------
- No STRIPE_SECRET_KEY            -> payments disabled (503, nothing charged)
- sk_test_... / rk_test_... key   -> test mode, always allowed
  (rk_ = restricted key, e.g. "full access except sensitive operations"
  — the preferred key type, as it cannot move money out)
- sk_live_... / rk_live_... key   -> refused unless PAYMENTS_LIVE_ENABLED=true
  (Mario must explicitly approve going live; a pasted live key alone can
  never start charging customers)
- Webhooks are verified with STRIPE_WEBHOOK_SECRET (HMAC-SHA256) before
  any payment state changes.

No card data ever touches this service: Stripe Checkout is hosted.
Only dependency is httpx (already in requirements.txt); the Stripe API is
called form-encoded, exactly as Stripe documents, with idempotency keys.
"""

from __future__ import annotations

import hashlib
import hmac
import os
import time
from decimal import ROUND_HALF_UP, Decimal
from typing import Any, Optional

import httpx

STRIPE_API_BASE = "https://api.stripe.com/v1"

# UK card fees, Stripe direct (stripe.com/gb/pricing, checked 15 Dec 2026).
# Monzo payment links run on Stripe with a negotiated premium rate
# (1.9% + 20p) but expose no API/webhooks/holds/splits, so they cannot
# automate this flow. PayPal Business is 2.9% + 30p for comparison.
CARD_FEES: dict[str, tuple[Decimal, int]] = {
    "standard_uk": (Decimal("1.5"), 20),
    "premium_uk": (Decimal("2.8"), 20),
    "eea": (Decimal("2.5"), 20),
    "international": (Decimal("3.15"), 20),
}
BILLING_FEE_PCT = Decimal("0.7")          # Stripe Billing, pay-as-you-go
CONNECT_ACTIVE_ACCOUNT_PENCE = 200        # £2 / monthly active account
CONNECT_PAYOUT_PCT = Decimal("0.25")      # of payout volume
CONNECT_PAYOUT_FIXED_PENCE = 10           # per payout sent
DISPUTE_FEE_PENCE = 2000                  # £20 per dispute received

SITESHIELD_FOUNDING_PENCE = 4900          # £49/site/month
SITESHIELD_TRIAL_DAYS = 28                # 4 free weeks

CAPTURE_OUTCOMES = (
    "completed", "cancelled_en_route", "attended_misdescribed", "cancelled_free",
)


def _pence(value: Decimal) -> int:
    return int(value.quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def split_pence(amount_pence: int) -> tuple[int, int]:
    """75% operator / 25% platform. Operator share rounds half-up;
    platform keeps the remainder so the parts always sum to the charge."""
    operator = _pence(Decimal(amount_pence) * Decimal(75) / Decimal(100))
    return operator, amount_pence - operator


def stripe_card_fee_pence(amount_pence: int, card_kind: str = "standard_uk") -> int:
    pct, fixed = CARD_FEES[card_kind]
    return _pence(Decimal(amount_pence) * pct / Decimal(100)) + fixed


def billing_fee_pence(amount_pence: int) -> int:
    return _pence(Decimal(amount_pence) * BILLING_FEE_PCT / Decimal(100))


def connect_payout_fee_pence(payout_pence: int) -> int:
    """Per-payout Connect cost, excluding the £2/month active-account fee."""
    return _pence(Decimal(payout_pence) * CONNECT_PAYOUT_PCT / Decimal(100)) \
        + CONNECT_PAYOUT_FIXED_PENCE


def capture_amount_pence(
    outcome: str,
    authorised_pence: int,
    cancellation_fee_pence: int,
    attendance_fee_pence: int,
) -> int:
    """How much of the hold to capture for a job outcome. 0 = release hold.
    Never captures more than was authorised."""
    if outcome == "completed":
        amount = authorised_pence
    elif outcome == "cancelled_en_route":
        amount = cancellation_fee_pence
    elif outcome == "attended_misdescribed":
        amount = attendance_fee_pence
    elif outcome == "cancelled_free":
        amount = 0
    else:
        raise ValueError(f"outcome must be one of {CAPTURE_OUTCOMES}")
    return max(0, min(amount, authorised_pence))


class PaymentsDisabled(Exception):
    """Raised when Stripe is not configured / not approved for this mode."""


class StripeError(Exception):
    def __init__(self, status: int, message: str) -> None:
        super().__init__(message)
        self.status = status
        self.message = message


def payments_mode(env: Optional[dict[str, str]] = None) -> str:
    """'disabled' | 'test' | 'live'. Live needs BOTH a live key and the
    explicit PAYMENTS_LIVE_ENABLED=true approval flag."""
    env = os.environ if env is None else env
    key = (env.get("STRIPE_SECRET_KEY") or "").strip()
    if key.startswith(("sk_test_", "rk_test_")):
        return "test"
    if (key.startswith(("sk_live_", "rk_live_"))
            and env.get("PAYMENTS_LIVE_ENABLED") == "true"):
        return "live"
    return "disabled"


def _flatten(params: dict[str, Any], prefix: str = "") -> list[tuple[str, str]]:
    """Nested dict/list -> Stripe form encoding: a[b][0][c]=value."""
    out: list[tuple[str, str]] = []
    for key, value in params.items():
        name = f"{prefix}[{key}]" if prefix else str(key)
        if isinstance(value, dict):
            out.extend(_flatten(value, name))
        elif isinstance(value, (list, tuple)):
            for i, item in enumerate(value):
                if isinstance(item, dict):
                    out.extend(_flatten(item, f"{name}[{i}]"))
                else:
                    out.append((f"{name}[{i}]", _scalar(item)))
        elif value is not None:
            out.append((name, _scalar(value)))
    return out


def _scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    return str(value)


class StripeClient:
    """Thin Stripe API client. `transport` is injectable for offline tests
    (httpx.MockTransport); production uses the real API."""

    def __init__(self, secret_key: str, transport: Optional[httpx.BaseTransport] = None) -> None:
        self._key = secret_key
        self._transport = transport

    @classmethod
    def from_env(cls, env: Optional[dict[str, str]] = None,
                 transport: Optional[httpx.BaseTransport] = None) -> "StripeClient":
        env = os.environ if env is None else env
        if payments_mode(env) == "disabled":
            raise PaymentsDisabled(
                "Stripe payments are not enabled: set STRIPE_SECRET_KEY "
                "(sk_test_.../rk_test_... for test mode; live also needs "
                "PAYMENTS_LIVE_ENABLED=true after Mario approves)")
        return cls(env["STRIPE_SECRET_KEY"].strip(), transport=transport)

    def post(self, path: str, params: dict[str, Any],
             idempotency_key: Optional[str] = None) -> dict[str, Any]:
        headers = {"Authorization": f"Bearer {self._key}",
                   "Content-Type": "application/x-www-form-urlencoded"}
        if idempotency_key:
            headers["Idempotency-Key"] = idempotency_key
        from urllib.parse import urlencode
        with httpx.Client(transport=self._transport, timeout=30) as client:
            res = client.post(f"{STRIPE_API_BASE}{path}",
                              content=urlencode(_flatten(params)),
                              headers=headers)
        try:
            body = res.json()
        except ValueError:
            body = {}
        if res.status_code >= 400:
            message = (body.get("error") or {}).get("message") or res.text[:200]
            raise StripeError(res.status_code, message)
        return body

    # -- Rescue Now ---------------------------------------------------------
    def create_rescue_checkout(
        self, *, job_id: str, reference: str, amount_pence: int,
        tariff: str, customer_email: Optional[str], base_url: str,
    ) -> dict[str, Any]:
        """Hosted Checkout that authorises (holds) the exact quote amount.
        Capture happens later, on job outcome."""
        operator, platform = split_pence(amount_pence)
        params: dict[str, Any] = {
            "mode": "payment",
            "success_url": f"{base_url}/request-rescue?paid=1&ref={reference}",
            "cancel_url": f"{base_url}/request-rescue?paid=0&ref={reference}",
            "client_reference_id": reference,
            "line_items": [{
                "quantity": 1,
                "price_data": {
                    "currency": "gbp",
                    "unit_amount": amount_pence,
                    "product_data": {
                        "name": f"Rescue Now {tariff} recovery {reference}",
                        "description": (
                            "Card pre-authorisation hold for your fixed-price "
                            "recovery. You are only charged when the job "
                            "completes (or the published cancellation/"
                            "attendance fee applies)."),
                    },
                },
            }],
            "payment_intent_data": {
                "capture_method": "manual",
                # Save the card so agreed extras / an expired hold can be
                # charged off-session under the terms the customer accepted.
                "setup_future_usage": "off_session",
                "description": f"Rescue Now {reference} ({tariff})",
                "metadata": {
                    "job_id": job_id, "reference": reference, "tariff": tariff,
                    "operator_payout_pence": operator,
                    "platform_fee_pence": platform,
                },
            },
            "metadata": {"job_id": job_id, "reference": reference, "tariff": tariff},
        }
        if customer_email:
            params["customer_email"] = customer_email
        return self.post("/checkout/sessions", params,
                         idempotency_key=f"rescue-checkout-{job_id}-{amount_pence}")

    def capture_payment_intent(self, payment_intent_id: str,
                               amount_pence: int) -> dict[str, Any]:
        """Capture all or part of a hold; the remainder is released."""
        return self.post(f"/payment_intents/{payment_intent_id}/capture",
                         {"amount_to_capture": amount_pence},
                         idempotency_key=f"capture-{payment_intent_id}-{amount_pence}")

    def cancel_payment_intent(self, payment_intent_id: str) -> dict[str, Any]:
        """Release a hold without charging (free cancellation)."""
        return self.post(f"/payment_intents/{payment_intent_id}/cancel", {},
                         idempotency_key=f"cancel-{payment_intent_id}")

    # -- SiteShield ---------------------------------------------------------
    def create_siteshield_subscription_checkout(
        self, *, customer_email: Optional[str], base_url: str,
        amount_pence: int = SITESHIELD_FOUNDING_PENCE,
        trial_days: int = SITESHIELD_TRIAL_DAYS,
    ) -> dict[str, Any]:
        """Stripe Billing subscription: 4 free weeks, then £49/site/month."""
        params: dict[str, Any] = {
            "mode": "subscription",
            "success_url": f"{base_url}/?subscribed=1",
            "cancel_url": f"{base_url}/?subscribed=0",
            "line_items": [{
                "quantity": 1,
                "price_data": {
                    "currency": "gbp",
                    "unit_amount": amount_pence,
                    "recurring": {"interval": "month"},
                    "product_data": {"name": "SiteShield Pro (per site)"},
                },
            }],
            "subscription_data": {
                "trial_period_days": trial_days,
                "metadata": {"product": "siteshield_pro_founding"},
            },
            "metadata": {"product": "siteshield_pro_founding"},
        }
        if customer_email:
            params["customer_email"] = customer_email
        return self.post("/checkout/sessions", params)


def verify_webhook_signature(payload: bytes, signature_header: str,
                             secret: str, tolerance_seconds: int = 300,
                             now: Optional[int] = None) -> bool:
    """Stripe webhook signing: header 't=<ts>,v1=<hmac-sha256 hex>' over
    '<ts>.<payload>'. Constant-time compare; stale timestamps rejected."""
    if not secret or not signature_header:
        return False
    parts = dict(
        piece.split("=", 1) for piece in signature_header.split(",") if "=" in piece)
    timestamp, signature = parts.get("t"), parts.get("v1")
    if not timestamp or not signature:
        return False
    try:
        ts = int(timestamp)
    except ValueError:
        return False
    if abs((now if now is not None else int(time.time())) - ts) > tolerance_seconds:
        return False
    expected = hmac.new(secret.encode(), f"{ts}.".encode() + payload,
                        hashlib.sha256).hexdigest()
    return hmac.compare_digest(expected, signature)

"""Automated Stripe payments tests — offline, mocked Stripe transport.

Covers: 75/25 split, exact UK fees, outcome capture amounts, the
live-key safety gate, webhook signature verification, and the full
checkout -> pre-authorised -> capture flow through the API.
"""

import hashlib
import hmac
import json
import os
import tempfile
import time
from urllib.parse import parse_qsl

import httpx
import pytest
from fastapi.testclient import TestClient

os.environ.pop("SUPABASE_URL", None)
os.environ.pop("SUPABASE_KEY", None)

import payments_stripe as sp
from main import SQLiteStore, create_app

API_KEY = "test-key"
HEADERS = {"X-API-Key": API_KEY}


# ---------------------------------------------------------------------------
# Money maths
# ---------------------------------------------------------------------------

def test_split_75_25_exact_examples():
    assert sp.split_pence(9000) == (6750, 2250)    # £90 emergency minimum
    assert sp.split_pence(6500) == (4875, 1625)    # £65 planned minimum
    assert sp.split_pence(2500) == (1875, 625)     # £25 cancellation
    assert sp.split_pence(2000) == (1500, 500)     # £20 planned cancellation
    assert sp.split_pence(9180) == (6885, 2295)    # 12-mile emergency car
    for amount in (1, 99, 101, 12345):
        operator, platform = sp.split_pence(amount)
        assert operator + platform == amount


def test_stripe_fees_exact_uk():
    assert sp.stripe_card_fee_pence(9000) == 155    # 1.5% + 20p on £90
    assert sp.stripe_card_fee_pence(6500) == 118    # £65 -> £1.18 (97.5p rounds up)
    assert sp.stripe_card_fee_pence(4900) == 94     # £49 SiteShield card fee
    assert sp.billing_fee_pence(4900) == 34         # 0.7% Billing on £49
    # Platform keeps on a £90 job after card fee: £22.50 - £1.55 = £20.95
    assert 2250 - sp.stripe_card_fee_pence(9000) == 2095
    # Connect per-payout fee on £67.50: 0.25% + 10p = 27p (excl £2/month)
    assert sp.connect_payout_fee_pence(6750) == 27


def test_capture_amount_by_outcome():
    # Emergency: authorised £150, cancellation £25, attendance £90
    assert sp.capture_amount_pence("completed", 15000, 2500, 9000) == 15000
    assert sp.capture_amount_pence("cancelled_en_route", 15000, 2500, 9000) == 2500
    assert sp.capture_amount_pence("attended_misdescribed", 15000, 2500, 9000) == 9000
    assert sp.capture_amount_pence("cancelled_free", 15000, 2500, 9000) == 0
    # Never capture more than authorised (attendance on a £65 planned job)
    assert sp.capture_amount_pence("attended_misdescribed", 6500, 2000, 6500) == 6500
    with pytest.raises(ValueError):
        sp.capture_amount_pence("whatever", 9000, 2500, 9000)


# ---------------------------------------------------------------------------
# Safety gates + webhook signing
# ---------------------------------------------------------------------------

def test_payments_mode_gates():
    assert sp.payments_mode({}) == "disabled"
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "sk_test_abc"}) == "test"
    # Restricted keys (rk_) are the preferred type: same gating.
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "rk_test_abc"}) == "test"
    # A live key alone must never charge: explicit approval flag required.
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "sk_live_abc"}) == "disabled"
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "rk_live_abc"}) == "disabled"
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "sk_live_abc",
                             "PAYMENTS_LIVE_ENABLED": "true"}) == "live"
    assert sp.payments_mode({"STRIPE_SECRET_KEY": "rk_live_abc",
                             "PAYMENTS_LIVE_ENABLED": "true"}) == "live"
    with pytest.raises(sp.PaymentsDisabled):
        sp.StripeClient.from_env({})


def _signed(payload: bytes, secret: str, ts: int) -> str:
    sig = hmac.new(secret.encode(), f"{ts}.".encode() + payload,
                   hashlib.sha256).hexdigest()
    return f"t={ts},v1={sig}"


def test_webhook_signature_verification():
    payload = b'{"type":"payment_intent.succeeded"}'
    now = int(time.time())
    header = _signed(payload, "whsec_test", now)
    assert sp.verify_webhook_signature(payload, header, "whsec_test", now=now)
    assert not sp.verify_webhook_signature(payload, header, "whsec_wrong", now=now)
    assert not sp.verify_webhook_signature(b"{}", header, "whsec_test", now=now)
    stale = _signed(payload, "whsec_test", now - 3600)
    assert not sp.verify_webhook_signature(payload, stale, "whsec_test", now=now)
    assert not sp.verify_webhook_signature(payload, "", "whsec_test", now=now)


# ---------------------------------------------------------------------------
# Checkout parameter shape (mocked transport)
# ---------------------------------------------------------------------------

def _mock_client(captured: list) -> sp.StripeClient:
    def handler(request: httpx.Request) -> httpx.Response:
        captured.append((str(request.url), dict(parse_qsl(request.content.decode()))))
        if request.url.path.endswith("/checkout/sessions"):
            return httpx.Response(200, json={
                "id": "cs_test_123", "url": "https://checkout.stripe.com/c/pay/cs_test_123",
                "payment_intent": "pi_test_123"})
        return httpx.Response(200, json={"id": "pi_test_123", "status": "succeeded"})
    return sp.StripeClient("sk_test_abc", transport=httpx.MockTransport(handler))


def test_rescue_checkout_is_manual_capture_exact_amount():
    captured = []
    client = _mock_client(captured)
    session = client.create_rescue_checkout(
        job_id="job-1", reference="RNJ-ABC123", amount_pence=9180,
        tariff="emergency", customer_email="a@b.co.uk",
        base_url="https://rescuenow-backend.onrender.com")
    assert session["url"].startswith("https://checkout.stripe.com/")
    _, form = captured[0]
    assert form["mode"] == "payment"
    assert form["line_items[0][price_data][unit_amount]"] == "9180"
    assert form["line_items[0][price_data][currency]"] == "gbp"
    assert form["payment_intent_data[capture_method]"] == "manual"
    assert form["payment_intent_data[metadata][operator_payout_pence]"] == "6885"
    assert form["payment_intent_data[metadata][platform_fee_pence]"] == "2295"


def test_siteshield_subscription_checkout_trial_then_49():
    captured = []
    client = _mock_client(captured)
    client.create_siteshield_subscription_checkout(
        customer_email=None, base_url="https://siteshield-pro-six.vercel.app")
    _, form = captured[0]
    assert form["mode"] == "subscription"
    assert form["line_items[0][price_data][unit_amount]"] == "4900"
    assert form["line_items[0][price_data][recurring][interval]"] == "month"
    assert form["subscription_data[trial_period_days]"] == "28"


# ---------------------------------------------------------------------------
# End-to-end API flow with mocked Stripe
# ---------------------------------------------------------------------------

@pytest.fixture()
def client(monkeypatch):
    monkeypatch.setenv("RESCUENOW_API_KEY", API_KEY)
    monkeypatch.setenv("STRIPE_SECRET_KEY", "sk_test_abc")
    monkeypatch.setenv("STRIPE_WEBHOOK_SECRET", "whsec_test")
    tmp = tempfile.mkdtemp()
    store = SQLiteStore(os.path.join(tmp, "test.db"))
    app = create_app(store)
    calls = []

    def handler(request: httpx.Request) -> httpx.Response:
        calls.append((request.url.path, dict(parse_qsl(request.content.decode()))))
        if request.url.path.endswith("/checkout/sessions"):
            return httpx.Response(200, json={
                "id": "cs_test_1", "url": "https://checkout.stripe.com/c/pay/cs_test_1",
                "payment_intent": None})
        return httpx.Response(200, json={"id": "pi_test_1", "status": "succeeded"})

    app.state.stripe_transport = httpx.MockTransport(handler)
    with TestClient(app) as c:
        c.calls = calls  # type: ignore[attr-defined]
        yield c


def _make_job(client) -> str:
    res = client.post("/jobs", headers=HEADERS, json={
        "customer": {"name": "Test Customer", "phone": "07700900001"},
        "vehicle_class": "car", "distance_miles": 12,
        "pickup_location": "Slough", "dropoff_location": "Reading",
        "tariff": "emergency",
    })
    assert res.status_code == 201, res.text
    return res.json()["id"]


def test_checkout_webhook_capture_flow(client):
    job_id = _make_job(client)
    res = client.post(f"/jobs/{job_id}/checkout", headers=HEADERS, json={})
    assert res.status_code == 200, res.text
    body = res.json()
    assert body["mode"] == "test"
    assert body["amount_pence"] == 9180  # 12-mile emergency car quote
    assert body["operator_payout_pence"] == 6885
    assert body["checkout_url"].startswith("https://checkout.stripe.com/")

    # Capture before the customer pays -> 409, nothing charged.
    res = client.post(f"/jobs/{job_id}/payment/capture", headers=HEADERS,
                      json={"outcome": "completed"})
    assert res.status_code == 409

    # Stripe webhook: customer authorised the hold.
    payload = json.dumps({
        "type": "checkout.session.completed",
        "data": {"object": {"id": "cs_test_1", "payment_intent": "pi_test_1",
                            "metadata": {"job_id": job_id}}},
    }).encode()
    header = _signed(payload, "whsec_test", int(time.time()))
    res = client.post("/webhooks/stripe", content=payload,
                      headers={"stripe-signature": header,
                               "Content-Type": "application/json"})
    assert res.status_code == 200, res.text

    # Unsigned webhook is rejected.
    res = client.post("/webhooks/stripe", content=payload,
                      headers={"Content-Type": "application/json"})
    assert res.status_code == 400

    # Job completes -> capture the full £91.80.
    res = client.post(f"/jobs/{job_id}/payment/capture", headers=HEADERS,
                      json={"outcome": "completed"})
    assert res.status_code == 200, res.text
    body = res.json()
    assert body["captured_pence"] == 9180
    assert body["operator_payout_pence"] == 6885
    assert body["platform_fee_pence"] == 2295
    assert body["payment"]["status"] == "captured"
    capture_calls = [f for path, f in client.calls if path.endswith("/capture")]
    assert capture_calls[-1]["amount_to_capture"] == "9180"


def test_cancelled_en_route_captures_fee_only(client):
    job_id = _make_job(client)
    client.post(f"/jobs/{job_id}/checkout", headers=HEADERS, json={})
    payload = json.dumps({
        "type": "payment_intent.amount_capturable_updated",
        "data": {"object": {"id": "pi_test_1", "metadata": {"job_id": job_id}}},
    }).encode()
    header = _signed(payload, "whsec_test", int(time.time()))
    client.post("/webhooks/stripe", content=payload,
                headers={"stripe-signature": header,
                         "Content-Type": "application/json"})
    res = client.post(f"/jobs/{job_id}/payment/capture", headers=HEADERS,
                      json={"outcome": "cancelled_en_route"})
    assert res.status_code == 200, res.text
    assert res.json()["captured_pence"] == 2500       # £25 emergency fee
    assert res.json()["operator_payout_pence"] == 1875


def test_payments_disabled_without_key(client, monkeypatch):
    monkeypatch.delenv("STRIPE_SECRET_KEY")
    job_id = _make_job(client)
    res = client.get("/payments/config")
    assert res.json() == {"provider": "stripe", "mode": "disabled",
                          "enabled": False, "operator_pct": 75, "platform_pct": 25}
    res = client.post(f"/jobs/{job_id}/checkout", headers=HEADERS, json={})
    assert res.status_code == 503

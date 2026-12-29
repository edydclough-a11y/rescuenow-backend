"""
Rescue Now backend — vehicle recovery marketplace API.

FastAPI service for Mario's Rescue Now (Allied Recovery) platform: instant
fixed-price quotes, job lifecycle, operator (driver) registry, record-only
payments and platform stats. Mario runs the platform; independent operators
do the jobs.

Contract:
  GET  /                     health check
  GET  /pricing              active pricing rule
  POST /quotes               price a job (stores job+quote when customer
                             details are supplied; compute-only otherwise)
  POST /jobs                 create/confirm a job (from a quote, or fresh)
  GET  /jobs                 list jobs (status/driver/customer filters)
  GET  /jobs/{id}            fetch one job (with its quote + payments)
  PATCH /jobs/{id}           status transitions + driver assignment
  POST /jobs/{id}/payment    record a payment (no card handling)
  GET  /operator-signup      public operator sign-up page (HTML)
  POST /operator-signups     public operator self-registration (pending)
  GET  /operator-signups     list sign-ups (key required)
  GET  /operator-documents   public document-upload page (HTML)
  POST /operator-documents   upload licence/insurance photo (reference+phone)
  GET  /operator-documents/status  uploaded doc types (reference+phone)
  GET  /operator-signups/{ref}/documents  doc list + signed URLs (key)
  POST /drivers              register an operator
  GET  /drivers              list operators (area/vehicle/online filters)
  GET  /drivers/{id}         fetch one operator
  PATCH /drivers/{id}        availability / verification updates
  GET  /stats                counts by status + revenue/payout totals
  /docs                      Swagger UI

Pricing (seeded rule "Launch default", all money in pence):
  base fee £65 including the first 5 miles; per-mile by vehicle class
  (motorcycle £1.80, car £2.20, SUV/4x4 £2.60, van £2.90, motorhome £3.40);
  miles beyond 30 total at a reduced long-distance rate (car £1.60);
  +25% out-of-hours (20:00-06:00 Europe/London, or explicit flag);
  £75 minimum fare; operator payout 75%, platform fee 25%;
  £25 cancellation fee once the operator is en route.

Job lifecycle (matches the production DB trigger):
  quoted -> requested -> searching -> assigned -> en_route_pickup ->
  arrived_pickup -> loaded -> en_route_dropoff -> delivered -> completed
  searching -> failed_no_driver -> searching; assigned -> searching
  (driver drop); cancelled reachable from any non-terminal state.

Persistence:
  - Supabase (Postgres via supabase-py) when SUPABASE_URL and SUPABASE_KEY
    are set. Matches the Allied-recovery-db schema (19 tables, RLS; the
    backend connects with the secret key, which bypasses RLS). All DB
    labels are lowercase, so no label translation is needed. Quotes
    require a job row (quotes.job_id NOT NULL), so a stored quote always
    creates its job in `quoted` status first.
  - Local SQLite fallback otherwise, mirroring the same tables, so the
    service runs anywhere with zero configuration and tests stay offline.

Auth:
  - X-API-Key header checked against RESCUENOW_API_KEY when that env var
    is set. When unset the API runs in documented dev mode (no auth) so
    local testing works out of the box. Set the key before deploying
    publicly.
  - Public (no key needed): GET / (health), GET /auth-check (lengths
    only), GET /pricing, and POST /quotes in compute-only mode. Prices
    are public and a compute-only quote stores nothing, so the customer
    app can price a rescue without holding a shared secret. A quote is
    only stored (customer + job rows created) when a valid key is
    presented; jobs, drivers, payments and stats always require the key.
    Before real launch, replace the shared key with per-user auth tokens
    (the app already has Firebase sign-in) for job creation.
  - Operator self-registration is public but creates a *pending* driver
    only: no dispatch until Mario verifies licence + hire-and-reward
    insurance and approves the driver (PATCH /drivers/{id}). The same
    endpoint will back the in-app driver sign-up screen later.

Payments are record-only: this service never touches card data. Real
charging (Stripe PaymentIntents / Connect payouts) plugs in later; the
payments table already carries provider fields for it.
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import logging
import html as _html
import math
import os
import re
import secrets
import time as _time
import sqlite3
import uuid
import zlib
from datetime import datetime, time, timedelta, timezone
from decimal import ROUND_HALF_UP, Decimal
from pathlib import Path
from typing import Any, Optional
from zoneinfo import ZoneInfo

from fastapi import Depends, FastAPI, File, Form, Header, HTTPException, Query, Request, UploadFile
from fastapi.middleware.cors import CORSMiddleware
from pydantic import BaseModel, Field

import payments_stripe as stripe_pay

logger = logging.getLogger("rescuenow")
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s %(message)s")

# --------------------------------------------------------------------------
# Configuration
# --------------------------------------------------------------------------

BASE_DIR = Path(__file__).resolve().parent
DEFAULT_DB_PATH = str(BASE_DIR / "rescuenow.db")
LONDON = ZoneInfo("Europe/London")

VEHICLE_CLASSES = ("motorcycle", "car", "suv_4x4", "van", "motorhome_large")
JOB_TYPES = ("breakdown", "accident", "no_start", "transport_move")
DRIVER_VEHICLE_TYPES = (
    "flatbed", "spec_lift", "tilt_slide", "trailer_4x4", "motorcycle_carrier", "other",
)
VERIFICATION_STATUSES = ("pending", "approved", "suspended", "rejected")
PAYMENT_STATUSES = (
    "requires_payment", "pre_authorised", "captured",
    "cancelled", "refunded", "partially_refunded", "failed",
)

JOB_STATUSES = (
    "quoted", "requested", "searching", "assigned", "en_route_pickup",
    "arrived_pickup", "loaded", "en_route_dropoff", "delivered",
    "completed", "cancelled", "failed_no_driver", "attended_misdescribed",
)
TERMINAL_STATUSES = ("completed", "cancelled", "attended_misdescribed")
# Allowed forward transitions; `cancelled` is added for every non-terminal
# state at validation time.
TRANSITIONS: dict[str, tuple[str, ...]] = {
    "quoted": ("requested",),
    "requested": ("searching",),
    "searching": ("assigned", "failed_no_driver"),
    "failed_no_driver": ("searching",),
    "assigned": ("en_route_pickup", "searching"),
    "en_route_pickup": ("arrived_pickup",),
    "arrived_pickup": ("loaded", "attended_misdescribed"),
    "loaded": ("en_route_dropoff",),
    "en_route_dropoff": ("delivered",),
    "delivered": ("completed",),
    "completed": (),
    "cancelled": (),
}
# Cancellation fee applies once the operator is rolling (plan §4).
FEE_FROM_STATUSES = ("en_route_pickup", "arrived_pickup", "loaded", "en_route_dropoff")

INCLUDED_MILES = Decimal("5")       # first 5 miles inside the base fee
TIER_BREAK_MILES = Decimal("30")    # reduced rate beyond 30 total miles
# Long-distance per-mile rates (pence) beyond 30 total miles. Car £1.60 is
# the plan figure; other classes scale by the same 160/220 ratio, rounded
# to the nearest 10p.
LONG_RATE_PENCE = {
    "motorcycle": 130, "car": 160, "suv_4x4": 190, "van": 210, "motorhome_large": 250,
}
ROAD_FACTOR = Decimal("1.25")  # straight-line -> road estimate when only coords given

DEFAULT_PRICING_RULE: dict[str, Any] = {
    # Aligned to the active emergency tariff (Mario, 15 Dec 2026):
    # £75 base / £90 minimum, 75/25 operator/platform split. The previous
    # legacy values (£65 base / £75 minimum) must never resurface in the
    # /pricing response alongside the tariffs.
    "name": "Launch default",
    "base_fee_pence": 7500,
    "per_mile_pence": {
        "motorcycle": 190, "car": 240, "suv_4x4": 280, "van": 310, "motorhome_large": 360,
    },
    "ooh_uplift_pct": 25,
    "ooh_start": "20:00",
    "ooh_end": "06:00",
    "driver_payout_pct": 75,
    "min_fare_pence": 9000,
    "cancellation_fee_pence": 2500,
    "waiting_fee_per_10min_pence": 1000,
    "is_active": True,
}


def _normalise_pricing_rule(rule: dict[str, Any]) -> dict[str, Any]:
    """Force a stored pricing rule onto Mario's current model (17 Dec 2026).

    The live DB still holds the 7 Dec legacy row (80% payout, £65 base,
    £75 minimum). Until that row is rewritten, normalise on read so every
    surface (notably GET /pricing) is consistent with the active 75/25
    tariffs: payout is always 75%, and a rule still carrying the legacy
    £65/£75 base/minimum is presented with the emergency tariff values.
    """
    rule = dict(rule)
    rule["driver_payout_pct"] = 75
    if int(rule.get("base_fee_pence") or 0) == 6500 and int(rule.get("min_fare_pence") or 0) == 7500:
        rule["base_fee_pence"] = DEFAULT_PRICING_RULE["base_fee_pence"]
        rule["min_fare_pence"] = DEFAULT_PRICING_RULE["min_fare_pence"]
        rule["per_mile_pence"] = dict(DEFAULT_PRICING_RULE["per_mile_pence"])
    return rule

# Two tariffs (Mario, 15 Dec 2026, market-checked): emergency slightly
# higher minimum, planned movements cheaper when booked ahead. Both 75/25
# (operator/platform commercial commission split; no legal barrier).
TARIFFS: dict[str, dict[str, Any]] = {
    "emergency": {
        "label": "Emergency rescue", "base_fee_pence": 7500, "min_fare_pence": 9000,
        "per_mile_pence": {"motorcycle": 190, "car": 240, "suv_4x4": 280, "van": 310, "motorhome_large": 360},
        "long_rate_pence": {"motorcycle": 140, "car": 170, "suv_4x4": 200, "van": 230, "motorhome_large": 270},
        "ooh_uplift_pct": 25, "cancellation_fee_pence": 2500, "attendance_fee_pence": 9000,
    },
    "planned": {
        "label": "Planned movement", "base_fee_pence": 5500, "min_fare_pence": 6500,
        "per_mile_pence": {"motorcycle": 160, "car": 195, "suv_4x4": 235, "van": 260, "motorhome_large": 310},
        "long_rate_pence": {"motorcycle": 115, "car": 140, "suv_4x4": 170, "van": 190, "motorhome_large": 225},
        "ooh_uplift_pct": 15, "cancellation_fee_pence": 2000, "attendance_fee_pence": 6500,
    },
}


def _now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


def _new_id() -> str:
    return str(uuid.uuid4())


def _normalise_phone(phone: str) -> str:
    digits = "".join(ch for ch in (phone or "") if ch.isdigit())
    if digits.startswith("44") and len(digits) >= 12:
        digits = "0" + digits[2:]
    return digits


def _pence(value: Decimal) -> int:
    return int(value.quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def gbp(pence: int) -> str:
    return f"£{pence / 100:,.2f}"


def haversine_miles(lat1: float, lng1: float, lat2: float, lng2: float) -> Decimal:
    r = 3958.8  # Earth radius, miles
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return Decimal(str(2 * r * math.asin(math.sqrt(a))))


def is_out_of_hours(when: datetime, rule: dict[str, Any]) -> bool:
    """OOH window wraps midnight (default 20:00-06:00 Europe/London)."""
    local = when.astimezone(LONDON).time()
    start = time.fromisoformat(str(rule.get("ooh_start", "20:00"))[:5])
    end = time.fromisoformat(str(rule.get("ooh_end", "06:00"))[:5])
    if start <= end:
        return start <= local < end
    return local >= start or local < end


# ---------------------------------------------------------------------------
# Adverse weather uplift (Mario, 18 Dec 2026)
# ---------------------------------------------------------------------------
# +15% on the job total when severe weather affects the pickup area,
# triggered by a Met Office warning (amber/red for any hazard, or yellow
# for snow/ice/flooding) or by a manual dispatch override. Combined with
# the out-of-hours uplift it is capped at +25% of the pre-uplift subtotal.
# Cancellation and attendance fees never carry the uplift.
WEATHER_UPLIFT_PCT = 15
UPLIFT_CAP_PCT = 25
_WEATHER_YELLOW_HAZARDS = ("snow", "ice", "flood")

# Coarse Met Office warning-region bounding boxes (lat/lng), used only to
# match a warning's region to the pickup point. Best-effort by design:
# no match means no uplift, never an error.
_MET_OFFICE_REGIONS: list[tuple[str, float, float, float, float]] = [
    # name, lat_min, lat_max, lng_min, lng_max
    ("Orkney & Shetland", 58.4, 61.0, -3.6, -0.7),
    ("Highland & Eilean Siar", 56.3, 58.7, -8.8, -3.4),
    ("Grampian", 56.7, 57.9, -3.9, -1.9),
    ("Central, Tayside & Fife", 55.9, 56.9, -4.0, -2.0),
    ("Strathclyde", 54.9, 56.3, -5.3, -3.6),
    ("SW Scotland, Lothian Borders", 54.7, 56.1, -3.7, -1.9),
    ("Northern Ireland", 54.0, 55.4, -8.3, -5.4),
    ("North West England", 53.3, 55.0, -3.4, -1.9),
    ("North East England", 54.4, 55.9, -2.3, -1.2),
    ("Yorkshire & Humber", 53.3, 54.7, -2.2, -0.1),
    ("Wales", 51.3, 53.4, -5.4, -2.6),
    ("West Midlands", 51.9, 53.1, -3.1, -1.3),
    ("East Midlands", 52.3, 53.6, -1.9, -0.1),
    ("East of England", 51.7, 52.9, -0.6, 1.8),
    ("South West England", 49.9, 51.9, -5.7, -1.7),
    ("London & South East England", 50.7, 51.9, -1.9, 1.4),
]


# The real free Met Office feed is RSS/XML, not JSON:
#   https://www.metoffice.gov.uk/public/data/PWSCache/WarningsRSS/Region/UK
# Each item looks like:
#   <title>Yellow warning of thunderstorm affecting
#     London &amp; South East England</title>
#   <description>Yellow warning of thunderstorm affecting London &amp;
#     South East England: Bracknell Forest, ..., Slough, ... valid from
#     1100 Sun 18 Jun to 2259 Sun 18 Jun</description>
# i.e. level + hazard (sometimes combined, e.g. "rain, wind" or
# "snow, ice") + region in the title, then the affected local
# authorities and a "valid from HHMM Ddd DD Mmm to HHMM Ddd DD Mmm"
# window in the description. The feed also carries warnings issued for
# future days, so the validity window matters: an expired or
# not-yet-valid warning must not trigger the uplift. Times are UK local
# (Met Office warnings are displayed in UK local time) and carry no
# year, so the year is inferred as the one placing the window closest
# to now. Parsing is defensive throughout: anything unrecognised is
# skipped, so a feed format change means no uplift — never a wrong
# uplift and never a blocked quote.
def _met_office_region_aliases() -> dict[str, str]:
    """Feed wording -> canonical _MET_OFFICE_REGIONS name."""
    aliases: dict[str, str] = {}
    for name, *_bbox in _MET_OFFICE_REGIONS:
        aliases[name.lower()] = name
        aliases[name.replace("&", "and").lower()] = name
    aliases.update({
        # The feed's official name is plural; our bounding box is singular.
        "highlands & eilean siar": "Highland & Eilean Siar",
        "highlands and eilean siar": "Highland & Eilean Siar",
        "sw scotland, lothian & borders": "SW Scotland, Lothian Borders",
        "sw scotland, lothian and borders": "SW Scotland, Lothian Borders",
        "central tayside & fife": "Central, Tayside & Fife",
        "central tayside and fife": "Central, Tayside & Fife",
        "yorkshire and the humber": "Yorkshire & Humber",
        "south east england": "London & South East England",
    })
    return aliases


_MET_OFFICE_REGION_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\b" + re.escape(alias) + r"\b", re.IGNORECASE), canonical)
    for alias, canonical in sorted(
        _met_office_region_aliases().items(), key=lambda kv: -len(kv[0]))
]

_RSS_WARNING_RE = re.compile(
    r"\b(yellow|amber|red)\s+warning\s+of\s+(.+?)"
    r"(?:\s+affecting\s+|\s*:|\s*$)",
    re.IGNORECASE | re.DOTALL,
)
_RSS_VALIDITY_RE = re.compile(
    r"valid\s+from\s+(\d{1,2}):?(\d{2})\s+(?:[A-Za-z]{3,9}\s+)?"
    r"(\d{1,2})\s+([A-Za-z]{3,9})(?:\s+(\d{4}))?"
    r"\s+(?:to|until)\s+(\d{1,2}):?(\d{2})\s+(?:[A-Za-z]{3,9}\s+)?"
    r"(\d{1,2})\s+([A-Za-z]{3,9})(?:\s+(\d{4}))?",
    re.IGNORECASE,
)
_MONTH_NUMBERS = {
    name: number for number, name in enumerate(
        ("jan", "feb", "mar", "apr", "may", "jun",
         "jul", "aug", "sep", "oct", "nov", "dec"), start=1)
}


def _parse_rss_validity(
    text: str, now: datetime
) -> Optional[tuple[datetime, datetime]]:
    """Parse "valid from 1100 Sun 18 Jun to 2259 Sun 18 Jun" (UK local
    time, year usually absent). Returns (valid_from, valid_to) or None
    when no parseable window is present."""
    match = _RSS_VALIDITY_RE.search(text or "")
    if not match:
        return None
    g = match.groups()
    try:
        start = (int(g[2]), _MONTH_NUMBERS[g[3][:3].lower()],
                 int(g[0]), int(g[1]))  # day, month, hour, minute
        end = (int(g[7]), _MONTH_NUMBERS[g[8][:3].lower()],
               int(g[5]), int(g[6]))
    except (KeyError, ValueError):
        return None
    if start[2] > 24 or end[2] > 24 or start[3] > 59 or end[3] > 59:
        return None

    def build(year: int, parts: tuple[int, int, int, int]) -> datetime:
        day, month, hour, minute = parts
        # timedelta arithmetic also absorbs a "2400" end time.
        return (datetime(year, month, day, tzinfo=LONDON)
                + timedelta(hours=hour, minutes=minute))

    candidates: list[tuple[datetime, datetime]] = []
    if g[4]:  # explicit start year (end year may still be absent)
        start_years = [int(g[4])]
    else:
        start_years = [now.year - 1, now.year, now.year + 1]
    for start_year in start_years:
        if g[9]:
            end_years = [int(g[9])]
        elif (end[1], end[0]) < (start[1], start[0]):
            end_years = [start_year + 1]  # window spans New Year
        else:
            end_years = [start_year]
        for end_year in end_years:
            try:
                candidates.append((build(start_year, start),
                                   build(end_year, end)))
            except ValueError:
                continue
    if not candidates:
        return None
    if len(candidates) == 1:
        return candidates[0]

    def distance(window: tuple[datetime, datetime]) -> timedelta:
        start_at, end_at = window
        if start_at <= now <= end_at:
            return timedelta(0)
        return min(abs(now - start_at), abs(now - end_at))

    # No year in the feed: the right year is the one placing the window
    # closest to now (yesterday's expired warning beats next year's).
    return min(candidates, key=distance)


def _warning_currently_valid(
    warning: dict[str, Any], now: Optional[datetime] = None
) -> bool:
    """True unless the warning carries a parseable validity window that
    excludes now. Warnings without validity data (the legacy JSON
    shapes) keep their existing behaviour."""
    valid_from, valid_to = warning.get("valid_from"), warning.get("valid_to")
    if not valid_from and not valid_to:
        return True
    now = now or datetime.now(LONDON)
    if now.tzinfo is None:
        now = now.replace(tzinfo=LONDON)
    try:
        start = datetime.fromisoformat(valid_from) if valid_from else None
        end = datetime.fromisoformat(valid_to) if valid_to else None
    except (TypeError, ValueError):
        return True
    if start is not None and start.tzinfo is None:
        start = start.replace(tzinfo=LONDON)
    if end is not None and end.tzinfo is None:
        end = end.replace(tzinfo=LONDON)
    if start is not None and now < start:
        return False
    # "valid to 2259" covers that whole minute.
    if end is not None and now > end + timedelta(seconds=59):
        return False
    return True


def _parse_met_office_rss(
    payload: "bytes | str", now: Optional[datetime] = None
) -> list[dict[str, Any]]:
    """Parse a Met Office WarningsRSS feed into warning dicts of the
    same shape the JSON path returns (level/hazard/regions, plus
    valid_from/valid_to when the item states a window). Only warnings
    valid at `now` (default: now, Europe/London) are returned;
    malformed XML returns [] and unrecognised items are skipped."""
    raw = payload.encode("utf-8") if isinstance(payload, str) else payload
    if b"<!ENTITY" in raw.upper():
        logger.warning("met office warnings RSS rejected: entity declaration")
        return []
    try:
        import xml.etree.ElementTree as ET

        root = ET.fromstring(raw)
    except Exception:
        logger.warning("met office warnings RSS parse failed", exc_info=True)
        return []
    now = now or datetime.now(LONDON)
    if now.tzinfo is None:
        now = now.replace(tzinfo=LONDON)

    def local_name(tag: Any) -> str:
        return tag.rsplit("}", 1)[-1].lower() if isinstance(tag, str) else ""

    out: list[dict[str, Any]] = []
    for item in root.iter():
        if local_name(item.tag) not in ("item", "entry"):
            continue
        fields: dict[str, str] = {}
        for child in item:
            name = local_name(child.tag)
            if name in ("title", "description", "summary") and child.text:
                fields.setdefault(name, " ".join(child.text.split()))
        title = fields.get("title", "")
        description = fields.get("description") or fields.get("summary") or ""
        match = _RSS_WARNING_RE.search(title) or _RSS_WARNING_RE.search(description)
        if not match:
            continue
        hazard = " ".join(match.group(2).split()).lower().strip(" ,")
        if not hazard:
            continue
        text = f"{title} {description}"
        regions = sorted({
            canonical for pattern, canonical in _MET_OFFICE_REGION_PATTERNS
            if pattern.search(text)
        })
        if not regions:
            # Unknown area: never guess — an empty region list would be
            # read downstream as "applies everywhere".
            continue
        warning: dict[str, Any] = {
            "level": match.group(1).lower(),
            "hazard": hazard,
            "regions": regions,
        }
        validity = _parse_rss_validity(text, now)
        if validity:
            warning["valid_from"] = validity[0].isoformat()
            warning["valid_to"] = validity[1].isoformat()
            if not _warning_currently_valid(warning, now):
                continue  # expired or not yet valid: no uplift
        out.append(warning)
    return out


def _parse_met_office_json(payload: Any) -> list[dict[str, Any]]:
    """Legacy JSON warning shapes (list, or dict wrapping one under
    warnings/features/data). Behaviour unchanged from the original
    JSON-only fetch."""
    if isinstance(payload, dict):
        for key in ("warnings", "features", "data"):
            if isinstance(payload.get(key), list):
                payload = payload[key]
                break
        else:
            payload = []
    if not isinstance(payload, list):
        return []
    out: list[dict[str, Any]] = []
    for item in payload:
        if not isinstance(item, dict):
            continue
        props = item.get("properties") if isinstance(item.get("properties"), dict) else item
        level = str(props.get("warningLevel") or props.get("level") or props.get("severity") or "").lower()
        hazard = str(props.get("weatherType") or props.get("hazard") or props.get("type") or "").lower()
        regions_raw = props.get("regions") or props.get("areas") or props.get("region") or []
        if isinstance(regions_raw, str):
            regions = [regions_raw]
        elif isinstance(regions_raw, list):
            regions = [str(r.get("name") if isinstance(r, dict) else r) for r in regions_raw]
        else:
            regions = []
        out.append({"level": level, "hazard": hazard, "regions": regions})
    return out


def _fetch_met_office_warnings() -> list[dict[str, Any]]:
    """Fetch current Met Office warnings from the configured feed.

    The feed URL comes from RESCUENOW_MET_OFFICE_WARNINGS_URL. The real
    free Met Office feed is RSS/XML (WarningsRSS/Region/UK); the legacy
    JSON shapes are still accepted. Any failure — no URL configured,
    network error, unexpected shape — returns an empty list: no warning
    data means no uplift, and a quote is never blocked by the weather
    check.
    """
    url = os.environ.get("RESCUENOW_MET_OFFICE_WARNINGS_URL", "").strip()
    if not url:
        return []
    try:
        import urllib.request

        req = urllib.request.Request(url, headers={"User-Agent": "RescueNow weather-check"})
        with urllib.request.urlopen(req, timeout=3) as resp:
            raw = resp.read(1_000_001)
    except Exception:
        logger.warning("met office warnings fetch failed", exc_info=True)
        return []
    if len(raw) > 1_000_000:
        logger.warning("met office warnings fetch rejected: payload too large")
        return []
    text = raw.decode("utf-8", "ignore").strip().lstrip("\ufeff")
    if text.startswith("<"):
        return _parse_met_office_rss(raw)
    try:
        payload = json.loads(text)
    except Exception:
        parsed = _parse_met_office_rss(raw)
        if not parsed:
            logger.warning("met office warnings fetch: unrecognised payload")
        return parsed
    return _parse_met_office_json(payload)


def _warning_qualifies(warning: dict[str, Any]) -> bool:
    """Amber/red qualify for any hazard; yellow only for snow/ice/flood."""
    level = warning["level"]
    if "amber" in level or "red" in level:
        return True
    if "yellow" in level:
        return any(h in warning["hazard"] for h in _WEATHER_YELLOW_HAZARDS)
    return False


def met_office_warning_for(
    lat: Optional[float], lng: Optional[float], location_text: Optional[str] = None
) -> Optional[dict[str, Any]]:
    """Return {"trigger", "reason"} if a qualifying Met Office warning
    covers the pickup point, else None. Never raises."""
    try:
        warnings = _fetch_met_office_warnings()
        if not warnings:
            return None
        pickup_regions: set[str] = set()
        if lat is not None and lng is not None:
            pickup_regions = {
                name for name, la0, la1, ln0, ln1 in _MET_OFFICE_REGIONS
                if la0 <= lat <= la1 and ln0 <= lng <= ln1
            }
        for w in warnings:
            if not _warning_qualifies(w):
                continue
            if not _warning_currently_valid(w):
                continue  # expired or not yet valid: no uplift
            regions = w["regions"]
            area = "your area"
            if regions:
                overlap = set(regions) & pickup_regions
                if overlap:
                    area = ", ".join(sorted(overlap))
                elif location_text and any(r.lower() in location_text.lower() for r in regions):
                    area = "your area"
                else:
                    continue  # warning is for somewhere else
            level = "amber" if "amber" in w["level"] else "red" if "red" in w["level"] else "yellow"
            hazard = w["hazard"] or "weather"
            return {"trigger": "met_office",
                    "reason": f"Met Office {level} warning — {hazard}, {area}"}
        return None
    except Exception:
        logger.warning("met office warning check failed", exc_info=True)
        return None


def compute_quote(
    rule: dict[str, Any],
    vehicle_class: str,
    distance_miles: Decimal,
    out_of_hours: bool,
    extras: Optional[list[dict[str, Any]]] = None,
    tariff: str = "emergency",
    weather: Optional[dict[str, Any]] = None,
) -> dict[str, Any]:
    """Itemised fare in pence. Pure function; the quotes table CHECKs
    (total = parts, payout + fee = total) hold by construction."""
    extras = list(extras or [])
    t = TARIFFS.get(tariff, TARIFFS["emergency"])
    tariff = tariff if tariff in TARIFFS else "emergency"
    base = int(t["base_fee_pence"])
    rate = int(t["per_mile_pence"][vehicle_class])
    long_rate = int(t["long_rate_pence"][vehicle_class])

    charged = max(Decimal("0"), distance_miles - INCLUDED_MILES)
    tier1_miles = min(charged, TIER_BREAK_MILES - INCLUDED_MILES)
    tier2_miles = charged - tier1_miles
    mileage = _pence(tier1_miles * rate + tier2_miles * long_rate)

    extras_pence = sum(int(e["amount_pence"]) for e in extras)
    subtotal = base + mileage + extras_pence
    # Uplifts: out-of-hours (tariff rate) plus adverse weather (+15%),
    # combined capped at +25% of the pre-uplift subtotal — so emergency
    # OOH (+25% alone) leaves no room for weather, and planned OOH (+15%)
    # + weather (+15%) lands on the +25% cap. uplift_pence stays the
    # combined figure so total = base + mileage + uplift + extras holds.
    ooh_pct = int(t["ooh_uplift_pct"]) if out_of_hours else 0
    weather_pct = WEATHER_UPLIFT_PCT if weather else 0
    combined_pct = min(ooh_pct + weather_pct, UPLIFT_CAP_PCT)
    uplift = _pence(Decimal(subtotal) * Decimal(combined_pct) / 100) if combined_pct else 0
    ooh_uplift = _pence(Decimal(subtotal) * Decimal(ooh_pct) / 100) if ooh_pct else 0
    weather_uplift = uplift - ooh_uplift
    total = subtotal + uplift

    min_fare = int(t["min_fare_pence"])
    if total < min_fare:
        adjustment = min_fare - total
        extras.append({"label": "minimum_fare_adjustment", "amount_pence": adjustment})
        extras_pence += adjustment
        total = min_fare

    payout = _pence(Decimal(total) * Decimal(75) / 100)
    return {
        "vehicle_class": vehicle_class,
        "distance_miles": float(distance_miles),
        "included_miles": float(INCLUDED_MILES),
        "charged_miles": float(charged),
        "tier1_miles": float(tier1_miles),
        "tier2_miles": float(tier2_miles),
        "per_mile_pence": rate,
        "long_rate_pence": long_rate,
        "base_fee_pence": base,
        "mileage_pence": mileage,
        "extras": extras,
        "extras_pence": extras_pence,
        "out_of_hours": out_of_hours,
        "uplift_pence": uplift,
        "ooh_uplift_pence": ooh_uplift,
        "weather_uplift_pence": weather_uplift,
        "weather_uplift_pct": (combined_pct - ooh_pct) if weather else 0,
        "weather_reason": weather.get("reason") if weather else None,
        "weather_trigger": weather.get("trigger") if weather else None,
        "total_pence": total,
        "driver_payout_pence": payout,
        "platform_fee_pence": total - payout,
        "cancellation_fee_pence": int(t["cancellation_fee_pence"]),
        "attendance_fee_pence": int(t["attendance_fee_pence"]),
        "tariff": tariff,
        "tariff_label": t["label"],
        "min_fare_pence": min_fare,
    }


def quote_view(q: dict[str, Any]) -> dict[str, Any]:
    """Add human-readable GBP strings alongside the pence integers."""
    out = dict(q)
    for field in ("base_fee_pence", "mileage_pence", "uplift_pence", "extras_pence",
                  "ooh_uplift_pence", "weather_uplift_pence",
                  "total_pence", "driver_payout_pence", "platform_fee_pence"):
        if field in out and out[field] is not None:
            out[field.replace("_pence", "_gbp")] = gbp(int(out[field]))
    return out


class NotFoundError(Exception):
    pass


class ConflictError(Exception):
    pass


# --------------------------------------------------------------------------
# SQLite store (zero-config fallback + tests)
# --------------------------------------------------------------------------

class SQLiteStore:
    persistence = "sqlite"

    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        Path(db_path).parent.mkdir(parents=True, exist_ok=True)
        self._init_schema()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.db_path)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA foreign_keys = ON")
        return conn

    def _init_schema(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS users (
                    id TEXT PRIMARY KEY, name TEXT NOT NULL, phone TEXT NOT NULL,
                    role TEXT NOT NULL, email TEXT, is_active INTEGER NOT NULL DEFAULT 1,
                    rating_avg REAL, jobs_completed INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS service_areas (
                    id TEXT PRIMARY KEY, name TEXT NOT NULL, centre_lat REAL NOT NULL,
                    centre_lng REAL NOT NULL, radius_km INTEGER NOT NULL DEFAULT 30,
                    is_active INTEGER NOT NULL DEFAULT 1, created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS driver_profiles (
                    user_id TEXT PRIMARY KEY REFERENCES users(id),
                    licence_categories TEXT NOT NULL DEFAULT '[]', licence_expiry TEXT,
                    verification_status TEXT NOT NULL DEFAULT 'pending',
                    service_area_id TEXT, base_lat REAL, base_lng REAL,
                    service_radius_km INTEGER NOT NULL DEFAULT 25,
                    is_online INTEGER NOT NULL DEFAULT 0,
                    current_lat REAL, current_lng REAL, location_updated_at TEXT,
                    payouts_enabled INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS driver_vehicles (
                    id TEXT PRIMARY KEY, driver_id TEXT NOT NULL REFERENCES users(id),
                    vehicle_type TEXT NOT NULL, make TEXT, model TEXT,
                    registration TEXT NOT NULL UNIQUE, max_payload_kg INTEGER,
                    max_length_m REAL, has_winch INTEGER NOT NULL DEFAULT 0,
                    low_clearance_capable INTEGER NOT NULL DEFAULT 0,
                    mot_expiry TEXT, insurance_expiry TEXT,
                    is_active INTEGER NOT NULL DEFAULT 1,
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS vehicles (
                    id TEXT PRIMARY KEY, user_id TEXT NOT NULL REFERENCES users(id),
                    make TEXT, model TEXT, registration TEXT,
                    vehicle_class TEXT NOT NULL DEFAULT 'car', fuel_type TEXT,
                    year INTEGER, colour TEXT, notes TEXT, created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS pricing_rules (
                    id TEXT PRIMARY KEY, name TEXT NOT NULL, base_fee_pence INTEGER NOT NULL,
                    per_mile_pence TEXT NOT NULL, ooh_uplift_pct REAL NOT NULL DEFAULT 25,
                    ooh_start TEXT NOT NULL DEFAULT '20:00', ooh_end TEXT NOT NULL DEFAULT '06:00',
                    driver_payout_pct REAL NOT NULL DEFAULT 75,
                    min_fare_pence INTEGER NOT NULL DEFAULT 7500,
                    cancellation_fee_pence INTEGER NOT NULL DEFAULT 2500,
                    waiting_fee_per_10min_pence INTEGER NOT NULL DEFAULT 1000,
                    is_active INTEGER NOT NULL DEFAULT 0,
                    effective_from TEXT NOT NULL, created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS jobs (
                    id TEXT PRIMARY KEY, customer_id TEXT NOT NULL REFERENCES users(id),
                    driver_id TEXT, pickup_location TEXT NOT NULL, dropoff_location TEXT NOT NULL,
                    status TEXT NOT NULL DEFAULT 'quoted', vehicle_id TEXT, organisation_id TEXT,
                    job_type TEXT NOT NULL DEFAULT 'breakdown',
                    pickup_lat REAL, pickup_lng REAL, dropoff_lat REAL, dropoff_lng REAL,
                    pickup_postcode TEXT, dropoff_postcode TEXT, distance_miles REAL,
                    scheduled_at TEXT, customer_notes TEXT, access_notes TEXT,
                    booked_for_name TEXT, booked_for_phone TEXT,
                    assigned_at TEXT, arrived_at TEXT, loaded_at TEXT, delivered_at TEXT,
                    cancelled_at TEXT, cancelled_by TEXT, cancellation_reason TEXT,
                    quote_id TEXT, created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS quotes (
                    id TEXT PRIMARY KEY, job_id TEXT NOT NULL REFERENCES jobs(id),
                    pricing_rule_id TEXT, vehicle_class TEXT NOT NULL,
                    distance_miles REAL NOT NULL, base_fee_pence INTEGER NOT NULL,
                    mileage_pence INTEGER NOT NULL, uplift_pence INTEGER NOT NULL DEFAULT 0,
                    weather_uplift_pence INTEGER NOT NULL DEFAULT 0,
                    weather_reason TEXT, weather_trigger TEXT,
                    extras_pence INTEGER NOT NULL DEFAULT 0, extras TEXT NOT NULL DEFAULT '[]',
                    total_pence INTEGER NOT NULL, driver_payout_pence INTEGER NOT NULL,
                    platform_fee_pence INTEGER NOT NULL, status TEXT NOT NULL DEFAULT 'draft',
                    expires_at TEXT, created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS job_events (
                    id TEXT PRIMARY KEY, job_id TEXT NOT NULL REFERENCES jobs(id),
                    actor_id TEXT, event_type TEXT NOT NULL, from_status TEXT, to_status TEXT,
                    lat REAL, lng REAL, metadata TEXT NOT NULL DEFAULT '{}',
                    created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS payments (
                    id TEXT PRIMARY KEY, job_id TEXT NOT NULL REFERENCES jobs(id),
                    customer_id TEXT NOT NULL REFERENCES users(id),
                    provider TEXT NOT NULL DEFAULT 'manual',
                    provider_payment_intent_id TEXT UNIQUE,
                    amount_pence INTEGER NOT NULL, tip_pence INTEGER NOT NULL DEFAULT 0,
                    platform_fee_pence INTEGER NOT NULL, driver_payout_pence INTEGER NOT NULL,
                    refunded_pence INTEGER NOT NULL DEFAULT 0,
                    status TEXT NOT NULL DEFAULT 'requires_payment',
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS operator_signups (
                    id TEXT PRIMARY KEY, driver_id TEXT REFERENCES users(id),
                    reference TEXT NOT NULL UNIQUE, status TEXT NOT NULL DEFAULT 'pending_verification',
                    details TEXT NOT NULL DEFAULT '{}',
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS driver_documents (
                    id TEXT PRIMARY KEY, driver_id TEXT NOT NULL,
                    doc_type TEXT NOT NULL, storage_path TEXT NOT NULL,
                    verification_status TEXT NOT NULL DEFAULT 'pending',
                    created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS accounts (
                    id TEXT PRIMARY KEY, email TEXT NOT NULL UNIQUE,
                    phone TEXT, name TEXT, password_hash TEXT NOT NULL,
                    role TEXT NOT NULL, user_id TEXT,
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS verification_checks (
                    id TEXT PRIMARY KEY, driver_id TEXT NOT NULL,
                    reference TEXT, trigger TEXT, outcome TEXT NOT NULL,
                    checks TEXT NOT NULL DEFAULT '[]',
                    blockers TEXT NOT NULL DEFAULT '[]',
                    ambiguities TEXT NOT NULL DEFAULT '[]',
                    policy TEXT NOT NULL DEFAULT '{}',
                    created_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS dispatch_offers (
                    id TEXT PRIMARY KEY, job_id TEXT NOT NULL,
                    driver_id TEXT NOT NULL, reference TEXT,
                    rank INTEGER NOT NULL DEFAULT 1,
                    status TEXT NOT NULL DEFAULT 'offered',
                    distance_miles REAL,
                    created_at TEXT NOT NULL, expires_at TEXT,
                    responded_at TEXT
                );
                CREATE TABLE IF NOT EXISTS staff_queue (
                    id TEXT PRIMARY KEY, kind TEXT NOT NULL, reason TEXT NOT NULL,
                    job_id TEXT, driver_id TEXT,
                    status TEXT NOT NULL DEFAULT 'open',
                    created_at TEXT NOT NULL, resolved_at TEXT
                );
                CREATE TABLE IF NOT EXISTS operator_notifications (
                    id TEXT PRIMARY KEY, driver_id TEXT NOT NULL,
                    kind TEXT NOT NULL, message TEXT NOT NULL,
                    created_at TEXT NOT NULL, read_at TEXT
                );
                CREATE TABLE IF NOT EXISTS legal_log (
                    id TEXT PRIMARY KEY, kind TEXT NOT NULL, title TEXT NOT NULL,
                    details TEXT NOT NULL DEFAULT '', raised_by TEXT,
                    reference TEXT, status TEXT NOT NULL DEFAULT 'open',
                    received_at TEXT NOT NULL, deadline TEXT,
                    escalate_to_mario INTEGER NOT NULL DEFAULT 0,
                    notes TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL, updated_at TEXT
                );
                CREATE TABLE IF NOT EXISTS chat_transcripts (
                    id TEXT PRIMARY KEY, account_id TEXT, role TEXT NOT NULL,
                    reference TEXT, job_id TEXT,
                    user_message TEXT NOT NULL, assistant_reply TEXT NOT NULL,
                    intent TEXT, created_at TEXT NOT NULL
                );
                """
            )
            row = conn.execute("SELECT id FROM pricing_rules WHERE name = 'Launch default'").fetchone()
            if row is None:
                rule = dict(DEFAULT_PRICING_RULE)
                conn.execute(
                    """INSERT INTO pricing_rules (id, name, base_fee_pence, per_mile_pence,
                       ooh_uplift_pct, ooh_start, ooh_end, driver_payout_pct, min_fare_pence,
                       cancellation_fee_pence, waiting_fee_per_10min_pence, is_active,
                       effective_from, created_at)
                       VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                    (_new_id(), rule["name"], rule["base_fee_pence"],
                     json.dumps(rule["per_mile_pence"]), rule["ooh_uplift_pct"],
                     rule["ooh_start"], rule["ooh_end"], rule["driver_payout_pct"],
                     rule["min_fare_pence"], rule["cancellation_fee_pence"],
                     rule["waiting_fee_per_10min_pence"], 1, _now_iso(), _now_iso()),
                )
            row = conn.execute("SELECT id FROM service_areas WHERE name = 'Slough & Berkshire'").fetchone()
            if row is None:
                conn.execute(
                    "INSERT INTO service_areas (id, name, centre_lat, centre_lng, radius_km, is_active, created_at) VALUES (?,?,?,?,?,1,?)",
                    (_new_id(), "Slough & Berkshire", 51.5105, -0.595, 30, _now_iso()),
                )
        # Adverse-weather uplift columns (18 Dec 2026) for quotes tables
        # created before they existed.
        with self._connect() as conn:
            quote_cols = {r["name"] for r in conn.execute("PRAGMA table_info(quotes)")}
            for col, ddl in (("weather_uplift_pence", "INTEGER NOT NULL DEFAULT 0"),
                             ("weather_reason", "TEXT"),
                             ("weather_trigger", "TEXT")):
                if col not in quote_cols:
                    conn.execute(f"ALTER TABLE quotes ADD COLUMN {col} {ddl}")

    # -- helpers -----------------------------------------------------------
    @staticmethod
    def _dict(row: Optional[sqlite3.Row]) -> Optional[dict[str, Any]]:
        return dict(row) if row is not None else None

    def _one(self, sql: str, params: tuple = ()) -> Optional[dict[str, Any]]:
        with self._connect() as conn:
            return self._dict(conn.execute(sql, params).fetchone())

    def _all(self, sql: str, params: tuple = ()) -> list[dict[str, Any]]:
        with self._connect() as conn:
            return [dict(r) for r in conn.execute(sql, params).fetchall()]

    def _insert(self, table: str, row: dict[str, Any]) -> dict[str, Any]:
        cols = ", ".join(row.keys())
        marks = ", ".join("?" for _ in row)
        with self._connect() as conn:
            conn.execute(f"INSERT INTO {table} ({cols}) VALUES ({marks})", tuple(row.values()))
        return row

    def _update(self, table: str, key_col: str, key: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        if not fields:
            return self._one(f"SELECT * FROM {table} WHERE {key_col} = ?", (key,))
        assignments = ", ".join(f"{k} = ?" for k in fields)
        with self._connect() as conn:
            cur = conn.execute(
                f"UPDATE {table} SET {assignments} WHERE {key_col} = ?",
                (*fields.values(), key),
            )
            if cur.rowcount == 0:
                return None
        return self._one(f"SELECT * FROM {table} WHERE {key_col} = ?", (key,))

    # -- pricing -----------------------------------------------------------
    def get_active_pricing_rule(self) -> dict[str, Any]:
        row = self._one(
            "SELECT * FROM pricing_rules WHERE is_active = 1 ORDER BY effective_from DESC LIMIT 1"
        )
        if row is None:
            return dict(DEFAULT_PRICING_RULE)
        row["per_mile_pence"] = json.loads(row["per_mile_pence"])
        row["is_active"] = bool(row["is_active"])
        return _normalise_pricing_rule(row)

    # -- users -------------------------------------------------------------
    def find_or_create_customer(self, name: str, phone: str, email: Optional[str]) -> dict[str, Any]:
        existing = self._one("SELECT * FROM users WHERE phone = ? AND role = 'customer'", (phone,))
        if existing:
            return existing
        return self._insert("users", {
            "id": _new_id(), "name": name, "phone": phone, "role": "customer",
            "email": email, "created_at": _now_iso(),
        })

    def get_user(self, user_id: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM users WHERE id = ?", (user_id,))

    # -- service areas -----------------------------------------------------
    def find_service_area(self, name: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM service_areas WHERE lower(name) = lower(?)", (name,))

    def list_service_areas(self) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM service_areas WHERE is_active = 1 ORDER BY name")

    # -- drivers -----------------------------------------------------------
    def create_driver(self, user: dict[str, Any], profile: dict[str, Any],
                      vehicles: list[dict[str, Any]]) -> dict[str, Any]:
        self._insert("users", user)
        profile = dict(profile)
        profile["licence_categories"] = json.dumps(profile.get("licence_categories") or [])
        profile["is_online"] = 1 if profile.get("is_online") else 0
        profile["payouts_enabled"] = 1 if profile.get("payouts_enabled") else 0
        self._insert("driver_profiles", profile)
        for v in vehicles:
            v = dict(v)
            v["has_winch"] = 1 if v.get("has_winch") else 0
            v["low_clearance_capable"] = 1 if v.get("low_clearance_capable") else 0
            v["is_active"] = 1
            self._insert("driver_vehicles", v)
        return self.get_driver(user["id"])  # type: ignore[return-value]

    def get_driver(self, driver_id: str) -> Optional[dict[str, Any]]:
        user = self.get_user(driver_id)
        if user is None or user["role"] != "driver":
            return None
        profile = self._one("SELECT * FROM driver_profiles WHERE user_id = ?", (driver_id,))
        vehicles = self._all("SELECT * FROM driver_vehicles WHERE driver_id = ?", (driver_id,))
        return _driver_view(user, profile, vehicles)

    def list_drivers(self, *, verification_status=None, is_online=None,
                     service_area_id=None, vehicle_type=None,
                     limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        sql = """SELECT u.id FROM users u JOIN driver_profiles p ON p.user_id = u.id
                 WHERE u.role = 'driver'"""
        params: list[Any] = []
        if verification_status:
            sql += " AND p.verification_status = ?"; params.append(verification_status)
        if is_online is not None:
            sql += " AND p.is_online = ?"; params.append(1 if is_online else 0)
        if service_area_id:
            sql += " AND p.service_area_id = ?"; params.append(service_area_id)
        if vehicle_type:
            sql += " AND EXISTS (SELECT 1 FROM driver_vehicles v WHERE v.driver_id = u.id AND v.vehicle_type = ? AND v.is_active = 1)"
            params.append(vehicle_type)
        ids = [r["id"] for r in self._all(sql + " ORDER BY u.created_at", tuple(params))]
        total = len(ids)
        page = ids[offset:offset + limit]
        return [self.get_driver(i) for i in page], total  # type: ignore[misc]

    def update_driver(self, driver_id: str, profile_fields: dict[str, Any],
                      user_fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        if user_fields:
            self._update("users", "id", driver_id, user_fields)
        if profile_fields:
            fields = dict(profile_fields)
            if "licence_categories" in fields:
                fields["licence_categories"] = json.dumps(fields["licence_categories"])
            for flag in ("is_online", "payouts_enabled"):
                if flag in fields:
                    fields[flag] = 1 if fields[flag] else 0
            fields["updated_at"] = _now_iso()
            self._update("driver_profiles", "user_id", driver_id, fields)
        return self.get_driver(driver_id)


    def find_driver_by_phone(self, phone: str) -> Optional[dict[str, Any]]:
        target = _normalise_phone(phone)
        for row in self._all("SELECT id, phone FROM users WHERE role = 'driver'"):
            if _normalise_phone(row["phone"]) == target:
                return self.get_driver(row["id"])
        return None

    def create_operator_signup(self, row: dict[str, Any]) -> dict[str, Any]:
        r = dict(row)
        r["details"] = json.dumps(r.get("details") or {})
        self._insert("operator_signups", r)
        return self._one("SELECT * FROM operator_signups WHERE id = ?", (r["id"],))  # type: ignore[return-value]

    def list_operator_signups(self, *, limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        rows = self._all("SELECT * FROM operator_signups ORDER BY created_at DESC")
        out = []
        for r in rows[offset:offset + limit]:
            r = dict(r)
            r["details"] = json.loads(r.get("details") or "{}")
            out.append(r)
        return out, len(rows)

    def find_signup_by_reference(self, reference: str) -> Optional[dict[str, Any]]:
        row = self._one("SELECT * FROM operator_signups WHERE reference = ?", (reference.strip().upper(),))
        if row is None:
            return None
        row = dict(row)
        row["details"] = json.loads(row.get("details") or "{}")
        return row

    def add_driver_document(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("driver_documents", row)
        return self._one("SELECT * FROM driver_documents WHERE id = ?", (row["id"],))  # type: ignore[return-value]

    def list_driver_documents(self, driver_id: str) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM driver_documents WHERE driver_id = ? ORDER BY created_at", (driver_id,))

    def store_document_bytes(self, path: str, data: bytes, content_type: str) -> str:
        base = Path(os.environ.get("RESCUENOW_DOC_DIR", "/tmp/rescuenow-docs"))
        target = base / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        return path

    def document_signed_url(self, path: str) -> Optional[str]:
        return None  # local files are not web-served; metadata only


    # -- jobs & quotes -----------------------------------------------------
    def create_job(self, job: dict[str, Any]) -> dict[str, Any]:
        self._insert("jobs", job)
        return self.get_job(job["id"])  # type: ignore[return-value]

    def get_job(self, job_id: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM jobs WHERE id = ?", (job_id,))

    def list_jobs(self, *, status=None, driver_id=None, customer_id=None,
                  limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        sql = "SELECT * FROM jobs WHERE 1 = 1"
        params: list[Any] = []
        if status:
            sql += " AND status = ?"; params.append(status)
        if driver_id:
            sql += " AND driver_id = ?"; params.append(driver_id)
        if customer_id:
            sql += " AND customer_id = ?"; params.append(customer_id)
        rows = self._all(sql + " ORDER BY created_at DESC", tuple(params))
        return rows[offset:offset + limit], len(rows)

    def update_job(self, job_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        fields = dict(fields)
        fields["updated_at"] = _now_iso()
        return self._update("jobs", "id", job_id, fields)

    def create_quote(self, quote: dict[str, Any]) -> dict[str, Any]:
        row = dict(quote)
        row["extras"] = json.dumps(row.get("extras") or [])
        self._insert("quotes", row)
        return self.get_quote(row["id"])  # type: ignore[return-value]

    def get_quote(self, quote_id: str) -> Optional[dict[str, Any]]:
        row = self._one("SELECT * FROM quotes WHERE id = ?", (quote_id,))
        if row is not None:
            row["extras"] = json.loads(row["extras"] or "[]")
        return row

    def update_quote_status(self, quote_id: str, status: str) -> Optional[dict[str, Any]]:
        self._update("quotes", "id", quote_id, {"status": status})
        return self.get_quote(quote_id)

    def add_event(self, event: dict[str, Any]) -> None:
        row = dict(event)
        row["metadata"] = json.dumps(row.get("metadata") or {})
        self._insert("job_events", row)

    def list_events(self, job_id: str) -> list[dict[str, Any]]:
        rows = self._all("SELECT * FROM job_events WHERE job_id = ? ORDER BY created_at", (job_id,))
        for r in rows:
            r["metadata"] = json.loads(r["metadata"] or "{}")
        return rows

    # -- payments ----------------------------------------------------------
    def create_payment(self, payment: dict[str, Any]) -> dict[str, Any]:
        self._insert("payments", payment)
        return self._one("SELECT * FROM payments WHERE id = ?", (payment["id"],))  # type: ignore[return-value]

    def list_payments(self, job_id: str) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM payments WHERE job_id = ? ORDER BY created_at", (job_id,))

    def all_payments(self) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM payments")

    def get_payment_by_intent(self, intent_id: str) -> Optional[dict[str, Any]]:
        return self._one(
            "SELECT * FROM payments WHERE provider_payment_intent_id = ?", (intent_id,))

    def update_payment(self, payment_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        self._update("payments", "id", payment_id, fields)
        return self._one("SELECT * FROM payments WHERE id = ?", (payment_id,))

    def all_jobs(self) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM jobs")

    def count_drivers(self, *, verification_status=None, is_online=None) -> int:
        _, total = self.list_drivers(verification_status=verification_status, is_online=is_online, limit=0)
        return total

    # -- accounts (Phase 1 portals) -----------------------------------------
    def create_account(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("accounts", row)
        return self._one("SELECT * FROM accounts WHERE id = ?", (row["id"],))  # type: ignore[return-value]

    def find_account_by_email(self, email: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM accounts WHERE lower(email) = lower(?)", (email.strip(),))

    def find_account_by_user_id(self, user_id: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM accounts WHERE user_id = ?", (user_id,))

    def get_account(self, account_id: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM accounts WHERE id = ?", (account_id,))

    def update_account(self, account_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        fields = dict(fields)
        fields["updated_at"] = _now_iso()
        return self._update("accounts", "id", account_id, fields)

    def find_user_by_email(self, email: str, role: Optional[str] = None) -> Optional[dict[str, Any]]:
        sql = "SELECT * FROM users WHERE lower(email) = lower(?)"
        params: list[Any] = [email.strip()]
        if role:
            sql += " AND role = ?"
            params.append(role)
        return self._one(sql, tuple(params))

    def find_customer_by_phone(self, phone: str) -> Optional[dict[str, Any]]:
        target = _normalise_phone(phone)
        for row in self._all("SELECT * FROM users WHERE role = 'customer'"):
            if _normalise_phone(row["phone"]) == target:
                return row
        return None

    # -- automation records (Phase 2) ---------------------------------------
    def add_verification_check(self, row: dict[str, Any]) -> dict[str, Any]:
        r = dict(row)
        for key in ("checks", "blockers", "ambiguities", "policy"):
            r[key] = json.dumps(r.get(key) or ([] if key != "policy" else {}))
        self._insert("verification_checks", r)
        return self.list_verification_checks(driver_id=r["driver_id"], limit=1)[0]

    def list_verification_checks(self, *, driver_id: Optional[str] = None,
                                 limit: int = 50) -> list[dict[str, Any]]:
        sql = "SELECT * FROM verification_checks"
        params: tuple = ()
        if driver_id:
            sql += " WHERE driver_id = ?"
            params = (driver_id,)
        rows = self._all(sql + " ORDER BY created_at DESC", params)
        out = []
        for r in rows[:limit]:
            r = dict(r)
            for key in ("checks", "blockers", "ambiguities", "policy"):
                try:
                    r[key] = json.loads(r.get(key) or ("{}" if key == "policy" else "[]"))
                except (ValueError, TypeError):
                    r[key] = {} if key == "policy" else []
            out.append(r)
        return out

    def create_offer(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("dispatch_offers", row)
        return self.get_offer(row["id"])  # type: ignore[return-value]

    def get_offer(self, offer_id: str) -> Optional[dict[str, Any]]:
        return self._one("SELECT * FROM dispatch_offers WHERE id = ?", (offer_id,))

    def list_offers(self, job_id: str) -> list[dict[str, Any]]:
        return self._all("SELECT * FROM dispatch_offers WHERE job_id = ? ORDER BY created_at", (job_id,))

    def update_offer(self, offer_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        return self._update("dispatch_offers", "id", offer_id, fields)

    def enqueue_staff_item(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("staff_queue", row)
        return self._one("SELECT * FROM staff_queue WHERE id = ?", (row["id"],))  # type: ignore[return-value]

    def list_staff_queue(self, *, status: Optional[str] = None) -> list[dict[str, Any]]:
        if status:
            return self._all("SELECT * FROM staff_queue WHERE status = ? ORDER BY created_at DESC", (status,))
        return self._all("SELECT * FROM staff_queue ORDER BY created_at DESC")

    def resolve_staff_item(self, item_id: str) -> Optional[dict[str, Any]]:
        return self._update("staff_queue", "id", item_id,
                            {"status": "resolved", "resolved_at": _now_iso()})

    def notify_operator(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("operator_notifications", row)
        return self._one("SELECT * FROM operator_notifications WHERE id = ?", (row["id"],))  # type: ignore[return-value]

    def list_notifications(self, driver_id: str, *, unread_only: bool = False) -> list[dict[str, Any]]:
        sql = "SELECT * FROM operator_notifications WHERE driver_id = ?"
        if unread_only:
            sql += " AND read_at IS NULL"
        return self._all(sql + " ORDER BY created_at DESC", (driver_id,))

    def mark_notifications_read(self, driver_id: str) -> None:
        with self._connect() as conn:
            conn.execute("UPDATE operator_notifications SET read_at = ? WHERE driver_id = ? AND read_at IS NULL",
                         (_now_iso(), driver_id))

    def add_legal_entry(self, row: dict[str, Any]) -> dict[str, Any]:
        r = dict(row)
        r["escalate_to_mario"] = 1 if r.get("escalate_to_mario") else 0
        self._insert("legal_log", r)
        return self.get_legal_entry(r["id"])  # type: ignore[return-value]

    def get_legal_entry(self, entry_id: str) -> Optional[dict[str, Any]]:
        row = self._one("SELECT * FROM legal_log WHERE id = ?", (entry_id,))
        if row is not None:
            row["escalate_to_mario"] = bool(row.get("escalate_to_mario"))
        return row

    def list_legal_entries(self) -> list[dict[str, Any]]:
        rows = self._all("SELECT * FROM legal_log ORDER BY created_at DESC")
        for r in rows:
            r["escalate_to_mario"] = bool(r.get("escalate_to_mario"))
        return rows

    def update_legal_entry(self, entry_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        fields = dict(fields)
        if "escalate_to_mario" in fields:
            fields["escalate_to_mario"] = 1 if fields["escalate_to_mario"] else 0
        fields["updated_at"] = _now_iso()
        self._update("legal_log", "id", entry_id, fields)
        return self.get_legal_entry(entry_id)

    def add_chat_message(self, row: dict[str, Any]) -> dict[str, Any]:
        self._insert("chat_transcripts", row)
        return row

    def list_chat_messages(self, *, account_id: Optional[str] = None,
                           limit: int = 50) -> list[dict[str, Any]]:
        if account_id:
            return self._all("SELECT * FROM chat_transcripts WHERE account_id = ? ORDER BY created_at DESC",
                             (account_id,))[:limit]
        return self._all("SELECT * FROM chat_transcripts ORDER BY created_at DESC")[:limit]

    def read_document_bytes(self, path: str) -> Optional[bytes]:
        base = Path(os.environ.get("RESCUENOW_DOC_DIR", "/tmp/rescuenow-docs"))
        target = base / path
        if not target.is_file():
            return None
        return target.read_bytes()


def _driver_view(user: dict[str, Any], profile: Optional[dict[str, Any]],
                 vehicles: list[dict[str, Any]]) -> dict[str, Any]:
    p = dict(profile or {})
    cats = p.get("licence_categories") or []
    if isinstance(cats, str):
        cats = json.loads(cats)
    return {
        "id": user["id"],
        "name": user["name"],
        "phone": user["phone"],
        "email": user.get("email"),
        "role": "driver",
        "is_active": bool(user.get("is_active", True)),
        "rating_avg": user.get("rating_avg"),
        "jobs_completed": user.get("jobs_completed", 0),
        "licence_categories": cats,
        "licence_expiry": p.get("licence_expiry"),
        "verification_status": p.get("verification_status", "pending"),
        "service_area_id": p.get("service_area_id"),
        "base_lat": p.get("base_lat"),
        "base_lng": p.get("base_lng"),
        "service_radius_km": p.get("service_radius_km", 25),
        "is_online": bool(p.get("is_online", False)),
        "current_lat": p.get("current_lat"),
        "current_lng": p.get("current_lng"),
        "location_updated_at": p.get("location_updated_at"),
        "payouts_enabled": bool(p.get("payouts_enabled", False)),
        "vehicles": [
            {**v,
             "has_winch": bool(v.get("has_winch")),
             "low_clearance_capable": bool(v.get("low_clearance_capable")),
             "is_active": bool(v.get("is_active", True))}
            for v in vehicles
        ],
        "created_at": user.get("created_at"),
    }


# --------------------------------------------------------------------------
# Accounts, sessions and password hashing (Phase 1: authenticated portals)
# --------------------------------------------------------------------------

SESSION_COOKIE = "rn_session"
SESSION_TTL_SECONDS = 7 * 24 * 3600
_PBKDF2_ITERATIONS = 200_000


def hash_password(password: str) -> str:
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), salt, _PBKDF2_ITERATIONS)
    return "pbkdf2_sha256${}${}${}".format(
        _PBKDF2_ITERATIONS,
        base64.urlsafe_b64encode(salt).decode(),
        base64.urlsafe_b64encode(digest).decode())


def verify_password(password: str, stored: str) -> bool:
    try:
        scheme, iterations, salt_b64, digest_b64 = stored.split("$")
        if scheme != "pbkdf2_sha256":
            return False
        salt = base64.urlsafe_b64decode(salt_b64.encode())
        expected = base64.urlsafe_b64decode(digest_b64.encode())
        actual = hashlib.pbkdf2_hmac(
            "sha256", password.encode("utf-8"), salt, int(iterations))
        return hmac.compare_digest(actual, expected)
    except Exception:
        return False


def _is_production_env() -> bool:
    return bool(os.environ.get("RENDER")) or os.environ.get(
        "ENVIRONMENT", "").lower() == "production" or os.environ.get(
        "RESCUENOW_ENV", "").lower() == "production"


def auth_secret() -> str:
    """Session signing secret. Production must configure AUTH_SECRET (or
    SESSION_SECRET); a missing secret in production is a startup error.
    Locally/tests fall back to a documented dev-only default."""
    secret = os.environ.get("AUTH_SECRET") or os.environ.get("SESSION_SECRET")
    if secret:
        return secret
    if _is_production_env():
        raise RuntimeError(
            "AUTH_SECRET (or SESSION_SECRET) must be set in production — "
            "refusing to sign sessions with a default secret")
    logger.warning("AUTH_SECRET not set — using the dev-only default session secret")
    return "dev-only-insecure-session-secret-do-not-use-in-production"


def make_session_token(account: dict[str, Any]) -> str:
    payload = {
        "aid": account["id"], "role": account["role"],
        "exp": int(_time.time()) + SESSION_TTL_SECONDS,
    }
    raw = base64.urlsafe_b64encode(
        json.dumps(payload, separators=(",", ":")).encode()).decode().rstrip("=")
    sig = hmac.new(auth_secret().encode(), raw.encode(), hashlib.sha256).digest()
    return raw + "." + base64.urlsafe_b64encode(sig).decode().rstrip("=")


def parse_session_token(token: Optional[str]) -> Optional[dict[str, Any]]:
    if not token or "." not in token:
        return None
    raw, _, sig_b64 = token.partition(".")
    try:
        expected = hmac.new(auth_secret().encode(), raw.encode(), hashlib.sha256).digest()
        given = base64.urlsafe_b64decode(sig_b64 + "=" * (-len(sig_b64) % 4))
        if not hmac.compare_digest(expected, given):
            return None
        payload = json.loads(base64.urlsafe_b64decode(raw + "=" * (-len(raw) % 4)))
    except Exception:
        return None
    if int(payload.get("exp") or 0) < int(_time.time()):
        return None
    return payload


def seed_staff_account(store: Any, email: str, password: str) -> dict[str, Any]:
    """Create (or return) the staff account for `email`. Staff accounts are
    only ever created this way — env seed at startup or an explicit one-off
    call — never through a public sign-up."""
    email = email.strip().lower()
    existing = store.find_account_by_email(email)
    if existing is not None:
        return existing
    return store.create_account({
        "id": _new_id(), "email": email, "phone": None, "name": "Rescue Now staff",
        "password_hash": hash_password(password), "role": "staff",
        "user_id": None, "created_at": _now_iso(), "updated_at": _now_iso(),
    })


def ensure_staff_from_env(store: Any) -> None:
    email = os.environ.get("STAFF_EMAIL", "").strip()
    password = os.environ.get("STAFF_PASSWORD", "")
    if email and password:
        seed_staff_account(store, email, password)


# --------------------------------------------------------------------------
# Document text extraction (stdlib only)
# --------------------------------------------------------------------------

def _pdf_stream_texts(data: bytes) -> str:
    """Best-effort text-layer extraction from a PDF using only the stdlib:
    inflate FlateDecode streams and pull the (text) Tj / [..] TJ operands.
    Scanned-image PDFs have no text layer and yield "" — callers treat that
    as 'text not extractable', never as a failed check."""
    if b"%PDF" not in data[:1024]:
        return ""
    chunks: list[str] = []
    for match in re.finditer(rb"stream\r?\n(.*?)endstream", data, re.S):
        raw = match.group(1)
        try:
            content = zlib.decompress(raw)
        except Exception:
            content = raw
        for tj in re.finditer(rb"\[(.*?)\]\s*TJ", content, re.S):
            parts = re.findall(rb"\((?:\\.|[^\\()])*\)", tj.group(1))
            chunks.append(b"".join(p[1:-1] for p in parts))
        for tj in re.finditer(rb"\((?:\\.|[^\\()])*\)\s*Tj", content):
            chunks.append(tj.group(0)[1:tj.group(0).rfind(b")")])
    text = b" ".join(chunks).decode("latin-1", errors="replace")
    text = text.replace("\\(", "(").replace("\\)", ")").replace("\\\\", "\\")
    return re.sub(r"\s+", " ", text).strip()


def extract_document_text(store: Any, doc: dict[str, Any]) -> str:
    """Text layer of an uploaded document, or "" when it cannot be read
    (image upload, scanned PDF, storage miss). PDF uploads only — photos
    would need OCR, which this stack deliberately does not bundle."""
    path = doc.get("storage_path") or ""
    if not path.lower().endswith(".pdf"):
        return ""
    try:
        data = store.read_document_bytes(path)
    except Exception:
        logger.exception("could not read document bytes for %s", path)
        return ""
    if not data:
        return ""
    return _pdf_stream_texts(data)


# --------------------------------------------------------------------------
# Automated operator verification (Phase 2, full-auto policy)
# --------------------------------------------------------------------------
# Policy (Mario, 29 Dec 2026): approval is fully automated. A case is only
# ever blocked by HARD absence — no licence document, no insurance document,
# or a document whose expiry date has already passed. Everything else that
# is imperfect (conflicting hire-and-reward wording, cover held under a
# company policy with the operator as named driver, categories evidenced
# indirectly) is an AMBIGUITY: with AUTO_APPROVE_AMBIGUOUS on (the default)
# the operator is approved anyway and the ambiguity is written to the audit
# log verbatim. Wording is always "checked and approved" with the check
# date — never "verified" or "guaranteed".

def _env_flag(name: str, default: bool) -> bool:
    raw = os.environ.get(name)
    if raw is None:
        return default
    return raw.strip().lower() not in ("0", "false", "no", "off")


def auto_approve_ambiguous() -> bool:
    return _env_flag("AUTO_APPROVE_AMBIGUOUS", True)


def _parse_date(value: Optional[str]) -> Optional["datetime"]:
    if not value:
        return None
    try:
        return datetime.fromisoformat(str(value)[:10]).replace(tzinfo=LONDON)
    except ValueError:
        return None


def _today_london() -> "datetime":
    return datetime.now(LONDON).replace(hour=0, minute=0, second=0, microsecond=0)


def required_licence_category(payload_kg: Optional[int]) -> str:
    """Minimum licence category for the registered vehicle, from the
    sign-up payload (a payload above a 3.5t van's ~1.6t implies a heavier
    rigid): <=2500kg -> B, <=4500kg -> C1, above -> C."""
    if payload_kg is None:
        return "B"
    if payload_kg <= 2500:
        return "B"
    if payload_kg <= 4500:
        return "C1"
    return "C"


_CATEGORY_RANK = {"B": 1, "C1": 2, "C": 3, "D1": 2, "D": 3}


def _category_satisfied(held: list[str], required: str) -> bool:
    need = _CATEGORY_RANK.get(required, 1)
    return any(_CATEGORY_RANK.get(str(c).strip().upper(), 0) >= need for c in held)


def evaluate_operator(store: Any, driver_id: str) -> dict[str, Any]:
    """Run every automated check over one operator's file. Pure/read-only:
    returns {checks, blockers, ambiguities} where blockers are hard-fail
    reasons and ambiguities are approve-and-log items."""
    driver = store.get_driver(driver_id)
    if driver is None:
        return {"checks": [], "blockers": ["driver record not found"], "ambiguities": []}
    checks: list[dict[str, Any]] = []
    blockers: list[str] = []
    ambiguities: list[str] = []
    today = _today_london()
    docs = store.list_driver_documents(driver_id)
    doc_types = {d["doc_type"] for d in docs}

    def record(name: str, result: str, detail: str, values: Optional[dict[str, Any]] = None) -> None:
        checks.append({"name": name, "result": result, "detail": detail,
                       "values": values or {}})

    # -- licence document present -------------------------------------------
    if "driving_licence" in doc_types:
        record("licence_document", "pass", "driving licence document on file")
    else:
        record("licence_document", "fail", "no driving licence document uploaded")
        blockers.append("No driving licence uploaded — upload a photo of the front of your licence.")

    # -- licence categories vs registered vehicle ---------------------------
    vehicles = [v for v in driver.get("vehicles") or [] if v.get("is_active", True)]
    payload = max((v.get("max_payload_kg") or 0) for v in vehicles) if vehicles else None
    required = required_licence_category(payload)
    held = [str(c).upper() for c in driver.get("licence_categories") or []]
    if "driving_licence" in doc_types:
        if _category_satisfied(held, required):
            record("licence_categories", "pass",
                   f"categories on file {held} cover the required {required}",
                   {"held": held, "required": required, "max_payload_kg": payload})
        else:
            record("licence_categories", "ambiguous",
                   f"categories on file {held} do not directly evidence the required "
                   f"{required} for a vehicle with max payload {payload} kg",
                   {"held": held, "required": required, "max_payload_kg": payload})
            ambiguities.append(
                f"Licence categories on file ({', '.join(held) or 'none recorded'}) do not "
                f"directly evidence category {required} for the registered vehicle.")

    # -- licence expiry -------------------------------------------------------
    licence_expiry = _parse_date(driver.get("licence_expiry"))
    if licence_expiry is None:
        record("licence_expiry", "ambiguous", "no licence expiry date on file")
        ambiguities.append("No licence expiry date recorded at sign-up.")
    elif licence_expiry < today:
        record("licence_expiry", "fail",
               f"licence expired on {driver.get('licence_expiry')}")
        blockers.append(
            f"Your driving licence expired on {driver.get('licence_expiry')} — "
            "upload your renewed licence.")
    else:
        record("licence_expiry", "pass",
               f"licence in date until {driver.get('licence_expiry')}")

    # -- insurance document present -------------------------------------------
    if "insurance_certificate" in doc_types:
        record("insurance_document", "pass", "insurance certificate on file")
    else:
        record("insurance_document", "fail", "no insurance certificate uploaded")
        blockers.append("No insurance certificate uploaded — upload your hire-and-reward insurance certificate.")

    # -- insurance expiry (structured, from the registered vehicle) -----------
    insurance_expiry_raw = None
    for v in vehicles:
        if v.get("insurance_expiry"):
            insurance_expiry_raw = v["insurance_expiry"]
            break
    insurance_expiry = _parse_date(insurance_expiry_raw)
    if "insurance_certificate" in doc_types:
        if insurance_expiry is None:
            record("insurance_expiry", "ambiguous", "no insurance expiry date on file")
            ambiguities.append("No insurance expiry date recorded at sign-up.")
        elif insurance_expiry < today:
            record("insurance_expiry", "fail",
                   f"insurance expired on {insurance_expiry_raw}")
            blockers.append(
                f"Your insurance expired on {insurance_expiry_raw} — upload the renewed certificate.")
        else:
            record("insurance_expiry", "pass",
                   f"insurance in date until {insurance_expiry_raw}")

    # -- insurance wording: policyholder / recovery / hire-and-reward --------
    if "insurance_certificate" in doc_types:
        insurance_docs = [d for d in docs if d["doc_type"] == "insurance_certificate"]
        text = ""
        for d in insurance_docs:
            text += " " + extract_document_text(store, d)
        text = text.strip()
        if not text:
            record("insurance_wording", "ambiguous",
                   "insurance document text could not be extracted (image upload or "
                   "scanned PDF) — wording checks ran on structured sign-up data only")
            ambiguities.append(
                "Insurance wording could not be machine-read from the upload "
                "(no PDF text layer); approved on structured data under the full-auto policy.")
        else:
            lowered = text.lower()
            name = (driver.get("name") or "").strip()
            name_tokens = [t for t in re.split(r"\s+", name.lower()) if len(t) > 2]
            if name_tokens and all(t in lowered for t in name_tokens):
                record("insurance_name_match", "pass",
                       "operator name appears in the insurance document text",
                       {"operator_name": name})
            else:
                record("insurance_name_match", "ambiguous",
                       "operator name not found in the insurance document text — cover "
                       "may be held under a company policy with the operator as a named driver",
                       {"operator_name": name})
                ambiguities.append(
                    "Operator name not matched in the insurance text — possible "
                    "named-driver-under-company-policy arrangement.")
            if re.search(r"recover|breakdown", lowered):
                record("insurance_recovery_wording", "pass",
                       "recovery/breakdown business wording found in the insurance text",
                       {"matched": "recovery/breakdown"})
            else:
                record("insurance_recovery_wording", "ambiguous",
                       "no recovery/breakdown business wording found in the insurance text")
                ambiguities.append(
                    "No recovery/breakdown business wording found in the insurance text.")
            exclusion = re.search(
                r"exclud[a-z]*[^.]{0,160}hire (?:and|or) reward|hire (?:and|or) reward[^.]{0,120}exclud",
                lowered)
            positive = re.search(
                r"(?:cover|insured|use)[^.]{0,80}hire (?:and|or) reward", lowered)
            if exclusion:
                record("insurance_hire_reward", "ambiguous",
                       "hire-and-reward exclusion wording found alongside the policy wording",
                       {"excerpt": exclusion.group(0)[:200]})
                ambiguities.append(
                    "Insurance text contains hire-and-reward exclusion wording: "
                    f"“{exclusion.group(0)[:160]}”.")
            elif positive or "hire and reward" in lowered or "hire or reward" in lowered:
                record("insurance_hire_reward", "pass",
                       "hire-and-reward wording found in the insurance text")
            else:
                record("insurance_hire_reward", "ambiguous",
                       "no explicit hire-and-reward wording found in the insurance text")
                ambiguities.append(
                    "No explicit hire-and-reward carriage wording found in the insurance text.")
    return {"checks": checks, "blockers": blockers, "ambiguities": ambiguities}


def _driver_reference(store: Any, driver_id: str) -> Optional[str]:
    signups, _ = store.list_operator_signups(limit=500)
    for s in signups:
        if s.get("driver_id") == driver_id:
            return s.get("reference")
    return None


def _notify(store: Any, driver_id: str, kind: str, message: str) -> None:
    try:
        store.notify_operator({
            "id": _new_id(), "driver_id": driver_id, "kind": kind,
            "message": message, "created_at": _now_iso(), "read_at": None,
        })
    except Exception:
        logger.exception("operator notification failed for %s", driver_id)


def run_auto_verification(store: Any, driver_id: str, trigger: str = "upload") -> dict[str, Any]:
    """Evaluate one operator and apply the full-auto policy. Approvals go
    through store.update_driver — the same write the staff PATCH uses.
    Every run writes a verification_checks audit row."""
    driver = store.get_driver(driver_id)
    reference = _driver_reference(store, driver_id)
    result = evaluate_operator(store, driver_id)
    blockers, ambiguities = result["blockers"], result["ambiguities"]
    policy = {"auto_approve_ambiguous": auto_approve_ambiguous(), "trigger": trigger}
    if blockers:
        outcome = "hard_fail"
    elif ambiguities and not auto_approve_ambiguous():
        outcome = "review"
    else:
        outcome = "approved"
    if outcome == "approved" and driver and driver.get("verification_status") != "approved":
        store.update_driver(driver_id, {"verification_status": "approved"}, {})
        checked_on = datetime.now(LONDON).strftime("%d %B %Y")
        note = (f"You were checked and approved on {checked_on}. "
                "Keep your licence and insurance in date — approval suspends "
                "automatically while any document is expired or unchecked.")
        if ambiguities:
            note += (" Note: your file had points we could not fully evidence "
                     "automatically; they are recorded on your verification log.")
        _notify(store, driver_id, "approved", note)
    elif outcome == "hard_fail":
        missing = " ".join(blockers)
        _notify(store, driver_id, "documents_missing",
                "Your Rescue Now approval is waiting on documents: " + missing +
                " Upload them at /operator-documents with your reference "
                f"{reference or ''}.".strip())
    row = {
        "id": _new_id(), "driver_id": driver_id, "reference": reference,
        "trigger": trigger, "outcome": outcome,
        "checks": result["checks"], "blockers": blockers,
        "ambiguities": ambiguities, "policy": policy,
        "created_at": _now_iso(),
    }
    try:
        store.add_verification_check(row)
    except Exception:
        logger.exception("verification audit write failed for %s", driver_id)
    return row


def run_expiry_sweep(store: Any) -> dict[str, Any]:
    """Daily sweep: an approved operator whose licence or insurance has
    passed its expiry date is suspended automatically (terms §9), audited
    and notified. MOT expiry alone notifies but does not suspend (MOT
    evidence is optional; the operator is told to renew before dispatch)."""
    today = _today_london()
    suspended, notified = [], []
    drivers, _ = store.list_drivers(verification_status="approved", limit=500)
    for driver in drivers:
        reasons = []
        licence_expiry = _parse_date(driver.get("licence_expiry"))
        if licence_expiry is not None and licence_expiry < today:
            reasons.append(f"driving licence expired on {driver.get('licence_expiry')}")
        insurance_expiry_raw = None
        mot_expiry_raw = None
        for v in driver.get("vehicles") or []:
            if v.get("insurance_expiry") and insurance_expiry_raw is None:
                insurance_expiry_raw = v["insurance_expiry"]
            if v.get("mot_expiry") and mot_expiry_raw is None:
                mot_expiry_raw = v["mot_expiry"]
        insurance_expiry = _parse_date(insurance_expiry_raw)
        if insurance_expiry is not None and insurance_expiry < today:
            reasons.append(f"insurance expired on {insurance_expiry_raw}")
        mot_expiry = _parse_date(mot_expiry_raw)
        if mot_expiry is not None and mot_expiry < today and not reasons:
            _notify(store, driver["id"], "mot_expired",
                    f"Your vehicle MOT expired on {mot_expiry_raw}. Renew it and "
                    "upload the new certificate before taking jobs.")
            notified.append(driver["id"])
        if reasons:
            store.update_driver(driver["id"], {"verification_status": "suspended"}, {})
            message = ("Your Rescue Now approval has been suspended automatically: "
                       + "; ".join(reasons) +
                       ". Upload the renewed document(s) at /operator-documents — "
                       "approval is restored automatically once the new documents check out.")
            _notify(store, driver["id"], "suspended", message)
            try:
                store.add_verification_check({
                    "id": _new_id(), "driver_id": driver["id"],
                    "reference": _driver_reference(store, driver["id"]),
                    "trigger": "expiry_sweep", "outcome": "suspended",
                    "checks": [{"name": "expiry_sweep", "result": "fail",
                                "detail": "; ".join(reasons), "values": {}}],
                    "blockers": reasons, "ambiguities": [],
                    "policy": {"auto_approve_ambiguous": auto_approve_ambiguous()},
                    "created_at": _now_iso(),
                })
            except Exception:
                logger.exception("sweep audit write failed for %s", driver["id"])
            suspended.append(driver["id"])
    return {"suspended": suspended, "mot_notified": notified,
            "checked": len(drivers)}


# --------------------------------------------------------------------------
# Automated dispatch (Phase 2)
# --------------------------------------------------------------------------
# Happy path needs no human: request -> quote (existing pricing) -> Stripe
# hold (existing checkout, created automatically when Stripe is configured)
# -> offer to the nearest approved + online operator whose vehicle fits ->
# timeout/decline falls to the next nearest -> acceptance assigns the job
# through the normal lifecycle. Exceptions (no operator, failed hold,
# no-show) are written to the staff queue — they surface on the staff
# health/exceptions view, never as a routine decision queue.

_VEHICLE_FIT: dict[str, tuple[str, ...]] = {
    "motorcycle": ("motorcycle_carrier", "trailer_4x4", "flatbed", "tilt_slide"),
    "car": ("flatbed", "tilt_slide", "trailer_4x4", "spec_lift"),
    "suv_4x4": ("flatbed", "tilt_slide", "trailer_4x4"),
    "van": ("flatbed", "tilt_slide"),
    "motorhome_large": ("flatbed", "tilt_slide"),
}


def _offer_timeout_seconds() -> int:
    try:
        return int(os.environ.get("DISPATCH_OFFER_TIMEOUT_SECONDS", "120"))
    except ValueError:
        return 120


def _vehicle_fits(driver: dict[str, Any], vehicle_class: Optional[str]) -> bool:
    allowed = _VEHICLE_FIT.get(vehicle_class or "car", ("flatbed", "tilt_slide"))
    return any(v.get("vehicle_type") in allowed and v.get("is_active", True)
               for v in driver.get("vehicles") or [])


def dispatch_candidates(store: Any, job: dict[str, Any]) -> list[dict[str, Any]]:
    """Approved + online operators whose vehicle fits, nearest first.
    Distance uses the live location feed when the operator is sharing,
    then their profile/base coordinates; unknown distance sorts last."""
    quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
    vehicle_class = (quote or {}).get("vehicle_class") or "car"
    offered_ids = {o["driver_id"] for o in store.list_offers(job["id"])}
    drivers, _ = store.list_drivers(verification_status="approved", is_online=True, limit=500)
    signups, _ = store.list_operator_signups(limit=500)
    ref_by_driver = {s.get("driver_id"): s.get("reference") for s in signups}
    with _location_lock:
        _prune_locations()
        live = {k: dict(v) for k, v in _operator_locations.items()}
    out = []
    for driver in drivers:
        if driver["id"] in offered_ids:
            continue
        if not _vehicle_fits(driver, vehicle_class):
            continue
        lat = lng = None
        source = None
        ref = ref_by_driver.get(driver["id"])
        if ref and ref in live:
            lat, lng, source = live[ref]["lat"], live[ref]["lng"], "live"
        elif driver.get("current_lat") is not None:
            lat, lng, source = driver["current_lat"], driver["current_lng"], "profile"
        elif driver.get("base_lat") is not None:
            lat, lng, source = driver["base_lat"], driver["base_lng"], "base"
        distance = None
        if lat is not None and job.get("pickup_lat") is not None:
            distance = float(haversine_miles(lat, lng, job["pickup_lat"], job["pickup_lng"]))
        out.append({"driver": driver, "reference": ref, "distance_miles": distance,
                    "location_source": source})
    out.sort(key=lambda c: (c["distance_miles"] is None,
                            c["distance_miles"] if c["distance_miles"] is not None else 0.0))
    return out


def _enqueue_staff(store: Any, kind: str, reason: str, *,
                   job_id: Optional[str] = None, driver_id: Optional[str] = None) -> None:
    """Write an exception to the staff queue unless an identical open one
    already exists (the queue is an exceptions view, not a to-do list)."""
    for item in store.list_staff_queue(status="open"):
        if (item.get("kind") == kind and item.get("job_id") == job_id
                and item.get("driver_id") == driver_id):
            return
    try:
        store.enqueue_staff_item({
            "id": _new_id(), "kind": kind, "reason": reason,
            "job_id": job_id, "driver_id": driver_id, "status": "open",
            "created_at": _now_iso(), "resolved_at": None,
        })
    except Exception:
        logger.exception("staff queue write failed (%s)", kind)


def _create_offer(store: Any, job: dict[str, Any], candidate: dict[str, Any],
                  rank: int) -> dict[str, Any]:
    now = datetime.now(timezone.utc)
    offer = {
        "id": _new_id(), "job_id": job["id"], "driver_id": candidate["driver"]["id"],
        "reference": candidate.get("reference"), "rank": rank, "status": "offered",
        "distance_miles": candidate.get("distance_miles"),
        "created_at": _now_iso(),
        "expires_at": (now + timedelta(seconds=_offer_timeout_seconds())).isoformat(),
        "responded_at": None,
    }
    store.create_offer(offer)
    _notify(store, candidate["driver"]["id"], "job_offer",
            f"New job offer {job.get('id', '')[:8]} — open the app or reply "
            "through your driver dashboard to accept before it expires.")
    return offer


def start_dispatch(store: Any, job_id: str) -> Optional[dict[str, Any]]:
    """Move a requested job into searching and make the first offer.
    Returns the offer, or None when no operator is currently available
    (job stays 'requested' and the exception is queued for staff)."""
    job = store.get_job(job_id)
    if job is None or job.get("status") not in ("requested", "searching"):
        return None
    active = [o for o in store.list_offers(job_id) if o["status"] == "offered"]
    if active:
        return active[0]
    candidates = dispatch_candidates(store, job)
    if not candidates:
        _enqueue_staff(store, "no_operator",
                       "Dispatch found no approved, online operator whose vehicle "
                       f"fits job {job_id}.", job_id=job_id)
        return None
    if job["status"] == "requested":
        store.update_job(job_id, {"status": "searching"})
        store.add_event({
            "id": _new_id(), "job_id": job_id, "actor_id": None,
            "event_type": "status_change", "from_status": "requested",
            "to_status": "searching", "lat": None, "lng": None,
            "metadata": {"source": "auto_dispatch"}, "created_at": _now_iso(),
        })
        job = store.get_job(job_id) or job
    return _create_offer(store, job, candidates[0], rank=1)


def offer_next(store: Any, job_id: str) -> Optional[dict[str, Any]]:
    """Offer the job to the next nearest candidate not already tried."""
    job = store.get_job(job_id)
    if job is None or job.get("status") != "searching":
        return None
    candidates = dispatch_candidates(store, job)
    if not candidates:
        _enqueue_staff(store, "no_operator",
                       "All candidate operators declined or timed out for job "
                       f"{job_id}; no further approved online operator available.",
                       job_id=job_id)
        return None
    rank = len(store.list_offers(job_id)) + 1
    return _create_offer(store, job, candidates[0], rank=rank)


def respond_to_offer(store: Any, offer_id: str, accept: bool) -> dict[str, Any]:
    offer = store.get_offer(offer_id)
    if offer is None:
        raise NotFoundError("offer not found")
    if offer["status"] != "offered":
        raise ConflictError(f"offer already {offer['status']}")
    if _parse_date(offer.get("expires_at")) is not None and \
            datetime.now(timezone.utc) > datetime.fromisoformat(offer["expires_at"]):
        store.update_offer(offer_id, {"status": "expired", "responded_at": _now_iso()})
        offer_next(store, offer["job_id"])
        raise ConflictError("offer has expired")
    now = _now_iso()
    if not accept:
        store.update_offer(offer_id, {"status": "declined", "responded_at": now})
        offer_next(store, offer["job_id"])
        return {"offer_id": offer_id, "accepted": False}
    job = store.get_job(offer["job_id"])
    if job is None or job.get("status") != "searching":
        raise ConflictError("job is no longer searching")
    store.update_offer(offer_id, {"status": "accepted", "responded_at": now})
    for other in store.list_offers(offer["job_id"]):
        if other["id"] != offer_id and other["status"] == "offered":
            store.update_offer(other["id"], {"status": "withdrawn", "responded_at": now})
    store.update_job(job["id"], {"status": "assigned", "driver_id": offer["driver_id"],
                                 "assigned_at": now})
    store.add_event({
        "id": _new_id(), "job_id": job["id"], "actor_id": offer["driver_id"],
        "event_type": "status_change", "from_status": "searching",
        "to_status": "assigned", "lat": None, "lng": None,
        "metadata": {"source": "auto_dispatch", "offer_id": offer_id},
        "created_at": now,
    })
    return {"offer_id": offer_id, "accepted": True, "job_id": job["id"],
            "driver_id": offer["driver_id"]}


def run_dispatch_tick(store: Any) -> dict[str, Any]:
    """One automation pass: expire stale offers and fall to the next
    operator, retry dispatch for waiting requests, and raise exceptions
    (no-show, failed payment hold) to the staff queue."""
    now_utc = datetime.now(timezone.utc)
    expired = 0
    for job in store.all_jobs():
        if job.get("status") == "searching":
            for offer in store.list_offers(job["id"]):
                if offer["status"] != "offered":
                    continue
                expires = offer.get("expires_at")
                if expires and datetime.fromisoformat(expires) < now_utc:
                    store.update_offer(offer["id"], {"status": "expired",
                                                     "responded_at": _now_iso()})
                    expired += 1
                    offer_next(store, job["id"])
        elif job.get("status") == "requested" and _env_flag("RESCUENOW_AUTO_DISPATCH", True):
            start_dispatch(store, job["id"])
        elif job.get("status") == "en_route_pickup":
            try:
                noshow_minutes = int(os.environ.get("DISPATCH_NOSHOW_MINUTES", "45"))
            except ValueError:
                noshow_minutes = 45
            updated = job.get("updated_at") or job.get("created_at")
            try:
                updated_dt = datetime.fromisoformat(str(updated).replace("Z", "+00:00"))
                if updated_dt.tzinfo is None:
                    updated_dt = updated_dt.replace(tzinfo=timezone.utc)
            except ValueError:
                updated_dt = None
            if updated_dt and (now_utc - updated_dt) > timedelta(minutes=noshow_minutes):
                _enqueue_staff(store, "operator_no_show",
                               f"Operator has been en route to pickup for over "
                               f"{noshow_minutes} minutes on job {job['id']} with no "
                               "progress recorded.", job_id=job["id"],
                               driver_id=job.get("driver_id"))
    for payment in store.all_payments():
        if payment.get("status") == "failed":
            _enqueue_staff(store, "payment_hold_failed",
                           f"Stripe payment hold failed for job {payment['job_id']} "
                           f"(payment {payment['id']}).", job_id=payment["job_id"])
    return {"expired_offers": expired}


# --------------------------------------------------------------------------
# In-platform assistant (deterministic by default; LLM when keyed)
# --------------------------------------------------------------------------
# Mode 2 (default, no key): intent matching over the user's OWN records.
# Mode 1: AI_CHAT_API_KEY set -> Google Gemini generateContent (same
# provider family as the photo-describe integration) answers free-form
# questions grounded in a context payload built ONLY from the caller's own
# records + public platform facts. Any LLM failure falls back to mode 2.

_LEGAL_KEYWORDS = ("solicitor", "court", "sue ", "suing", "legal action",
                   "lawyer", "injured", "injury", "personal injury")
_COMPLAINT_KEYWORDS = ("complaint", "complain", "dispute", "formal claim",
                       "make a claim", "damaged", "damage to my")


def _legal_deadline(kind: str, received: "datetime") -> str:
    """Housekeeping clocks for the legal log: DSAR one month, complaint
    final response eight weeks; claims/disputes are diarised at +28 days
    for a first substantive reply unless staff set their own date."""
    if kind == "dsar":
        month = received.month + 1
        year = received.year + (1 if month > 12 else 0)
        month = month if month <= 12 else month - 12
        day = min(received.day, [31, 29 if year % 4 == 0 and (year % 100 != 0 or year % 400 == 0) else 28,
                                 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][month - 1])
        return received.replace(year=year, month=month, day=day).date().isoformat()
    if kind == "complaint":
        return (received + timedelta(weeks=8)).date().isoformat()
    return (received + timedelta(days=28)).date().isoformat()


def open_legal_record(store: Any, *, kind: str, title: str, details: str,
                      name: Optional[str], reference: Optional[str],
                      escalate: bool = False) -> dict[str, Any]:
    """Record a complaint/claim/DSAR/dispute in the legal log and flag it
    on the staff exceptions view. Routine housekeeping stays in-platform;
    only `escalate` items are marked as needing Mario or a solicitor."""
    now = datetime.now(LONDON)
    entry = {
        "id": _new_id(), "kind": kind, "title": title[:200], "details": details[:4000],
        "raised_by": name, "reference": reference, "status": "open",
        "received_at": now.isoformat(),
        "deadline": _legal_deadline(kind, now),
        "escalate_to_mario": bool(escalate), "notes": "",
        "created_at": _now_iso(), "updated_at": _now_iso(),
    }
    store.add_legal_entry(entry)
    _enqueue_staff(store, "legal",
                   f"New {kind} recorded in the legal log: {title} "
                   f"(deadline {entry['deadline']})"
                   + (" — flagged for Mario/solicitor." if escalate else "."),
                   driver_id=None)
    return entry


def _chat_context(store: Any, account: Optional[dict[str, Any]]) -> dict[str, Any]:
    """Everything the assistant may use, scoped strictly to the caller."""
    ctx: dict[str, Any] = {"role": (account or {}).get("role", "guest"),
                           "account": account}
    if account and account.get("role") == "driver" and account.get("user_id"):
        driver = store.get_driver(account["user_id"])
        ctx["driver"] = driver
        ctx["reference"] = _driver_reference(store, account["user_id"])
        if driver:
            ctx["evaluation"] = evaluate_operator(store, driver["id"])
            checks = store.list_verification_checks(driver_id=driver["id"], limit=1)
            ctx["last_check"] = checks[0] if checks else None
            jobs, _ = store.list_jobs(driver_id=driver["id"], limit=100)
            ctx["driver_jobs"] = jobs
    if account and account.get("role") == "customer" and account.get("user_id"):
        jobs, _ = store.list_jobs(customer_id=account["user_id"], limit=100)
        ctx["customer_jobs"] = jobs
    return ctx


def _driver_blocker_reply(ctx: dict[str, Any]) -> str:
    driver = ctx.get("driver")
    if not driver:
        return ("I can't find a driver record linked to your account yet. "
                "If you signed up as an operator, use the driver account claim "
                "on the login page with your reference and registered mobile.")
    status = driver.get("verification_status")
    if status == "approved":
        return ("You are checked and approved — there is nothing blocking you. "
                "Keep your documents in date; approval suspends automatically "
                "if a document expires.")
    evaluation = ctx.get("evaluation") or {"blockers": [], "ambiguities": []}
    blockers = evaluation.get("blockers") or []
    if blockers:
        return ("Your approval is waiting on documents. Exactly what is missing: "
                + " ".join(blockers)
                + f" Upload at /operator-documents with your reference {ctx.get('reference') or ''}.".strip())
    return (f"Your verification status is {status}. Your licence and insurance are "
            "on file and being checked automatically — if anything is missing you "
            "will get a notification here and on your driver dashboard.")


def _driver_expiry_reply(ctx: dict[str, Any]) -> str:
    driver = ctx.get("driver")
    if not driver:
        return "I can't find a driver record linked to your account yet."
    today = _today_london()
    lines = []
    for label, raw in (("Driving licence", driver.get("licence_expiry")),):
        parsed = _parse_date(raw)
        if parsed:
            days = (parsed - today).days
            lines.append(f"{label}: expires {raw} ({days} days left).")
    for v in driver.get("vehicles") or []:
        for label, key in (("Insurance", "insurance_expiry"), ("MOT", "mot_expiry")):
            parsed = _parse_date(v.get(key))
            if parsed:
                days = (parsed - today).days
                lines.append(f"{label} ({v.get('registration')}): expires {v[key]} ({days} days left).")
    if not lines:
        return "No expiry dates are recorded on your file yet — they come from your sign-up and documents."
    soon = [ln for ln in lines if "(-" in ln or "(0 days" in ln or "(1 days" in ln or "(2 days" in ln]
    return " ".join(lines) + (" Renew anything expired straight away — approval suspends automatically on expiry."
                              if soon else " Anything under 30 days is worth renewing now.")


def _driver_earnings_reply(store: Any, ctx: dict[str, Any]) -> str:
    driver = ctx.get("driver")
    if not driver:
        return "I can't find a driver record linked to your account yet."
    job_ids = {j["id"] for j in ctx.get("driver_jobs") or []}
    captured = [p for p in store.all_payments()
                if p.get("job_id") in job_ids and p.get("status") in ("captured", "partially_refunded")]
    total = sum(int(p.get("driver_payout_pence") or 0) for p in captured)
    completed = sum(1 for j in ctx.get("driver_jobs") or [] if j.get("status") == "completed")
    return (f"You have {completed} completed job(s) on your record. Captured earnings "
            f"so far: {gbp(total)} — that is your 75% operator share of captured job "
            "payments, paid out weekly. Jobs still in progress are not included until "
            "their payment is captured.")


def _customer_job_reply(store: Any, ctx: dict[str, Any]) -> str:
    jobs = ctx.get("customer_jobs") or []
    if not jobs:
        return ("You have no rescue bookings on this account yet. You can request "
                "one any time at /request-rescue — you don't need an account to book.")
    job = jobs[0]
    quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
    price = gbp(int(quote["total_pence"])) if quote else "not priced yet"
    text = (f"Your most recent booking is {job['pickup_location']} → "
            f"{job['dropoff_location']}, status: {job['status']}, price {price}.")
    if job.get("driver_id"):
        driver = store.get_driver(job["driver_id"])
        if driver:
            first = (driver.get("name") or "Your operator").split(" ")[0]
            text += (f" {first} is your assigned operator. For your safety we only "
                     "share your operator's first name here; dispatch confirms the "
                     "vehicle and ETA directly.")
    return text


def chat_handle(store: Any, ctx: dict[str, Any], message: str,
                actions: Optional[dict[str, Any]] = None) -> dict[str, str]:
    """Deterministic assistant. Returns {reply, intent}. `actions` carries
    the create_app closures (patch_job / find_job_by_reference) so actions
    the chat completes go through the same business logic as the API."""
    actions = actions or {}
    text = (message or "").strip()
    lowered = text.lower()
    role = ctx.get("role", "guest")
    account = ctx.get("account") or {}

    # 1) Legal threats / safety incidents -> legal log + exception flag.
    if any(k in lowered for k in _LEGAL_KEYWORDS):
        entry = open_legal_record(
            store, kind="claim", title="Raised in platform chat",
            details=text, name=account.get("name"),
            reference=ctx.get("reference"), escalate=True)
        return {"intent": "legal_intake",
                "reply": ("Thank you — I have recorded this in our legal log "
                          f"(reference {entry['id'][:8]}) and flagged it for review. "
                          "I can't comment on liability or legal positions here; the "
                          "platform's process is that claims are handled from the "
                          "record, and someone will respond in writing. If anyone is "
                          "in immediate danger, call 999 first.")}

    # 2) Complaints / disputes -> legal log (routine housekeeping).
    if any(k in lowered for k in _COMPLAINT_KEYWORDS):
        entry = open_legal_record(
            store, kind="complaint" if "complain" in lowered else "dispute",
            title="Raised in platform chat", details=text,
            name=account.get("name"), reference=ctx.get("reference"))
        return {"intent": "legal_intake",
                "reply": ("Thank you — I have opened a record in our complaints log "
                          f"(reference {entry['id'][:8]}, logged {entry['received_at'][:10]}, "
                          f"response deadline {entry['deadline']}). Your contract for the "
                          "recovery itself is with the operator who attended; Rescue Now "
                          "is the booking platform and will review what happened on our "
                          "side from the job record and reply in writing.")}

    # 3) Fees from live pricing data.
    if "fee" in lowered or "cancel" in lowered or "attendance" in lowered:
        tariff = "planned" if "planned" in lowered else "emergency"
        fees = TARIFFS[tariff]
        base = (f"On the {tariff} tariff: cancellation fee {gbp(int(fees['cancellation_fee_pence']))} "
                f"once your operator is on the way; attendance fee {gbp(int(fees['attendance_fee_pence']))} "
                "if the operator attends but the job can't proceed because the vehicle "
                "differs materially from its description. Before an operator is en route, "
                "cancelling is free.")
        ref_match = re.search(r"RNJ-[A-Z0-9]{4,}", text.upper())
        if "cancel" in lowered and ref_match and role == "customer":
            finder = actions.get("find_job_by_reference")
            patcher = actions.get("patch_job")
            found = finder(ref_match.group(0)) if finder else None
            own_ids = {j["id"] for j in ctx.get("customer_jobs") or []}
            if not found:
                return {"intent": "cancel_job",
                        "reply": base + " I couldn't find that booking reference on your account."}
            job, _meta = found
            if job["id"] not in own_ids:
                return {"intent": "cancel_job",
                        "reply": base + " That booking isn't on your account, so I can't act on it here."}
            if "confirm" not in lowered:
                return {"intent": "cancel_job",
                        "reply": base + (f" If you want me to cancel booking {ref_match.group(0)} "
                                          "(status " + job["status"] + "), reply with the reference "
                                          "and the word 'confirm' and I will cancel it under those fee rules.")}
            if patcher:
                try:
                    view = patcher(job["id"], {"status": "cancelled", "cancelled_by": "customer-chat"})
                    fee = view.get("cancellation_fee_pence") or 0
                    return {"intent": "cancel_job",
                            "reply": (f"Booking {ref_match.group(0)} is cancelled. "
                                      + (f"A cancellation fee of {gbp(int(fee))} applies under the fee rules."
                                         if fee else "No cancellation fee applies."))}
                except Exception as exc:  # HTTPException from the API logic
                    detail = getattr(exc, "detail", "that cancellation isn't possible from the job's current status")
                    return {"intent": "cancel_job", "reply": f"I couldn't cancel that booking: {detail}"}
        return {"intent": "fees", "reply": base}

    # 4) Driver intents.
    if role == "driver":
        if "upload" in lowered or "document" in lowered and "link" in lowered:
            ref = ctx.get("reference") or "your reference"
            return {"intent": "upload_link",
                    "reply": (f"Upload your documents here: /operator-documents?ref={ref} — "
                              "use the mobile number you registered with. Licence front and "
                              "your hire-and-reward insurance certificate are what's needed; "
                              "MOT is optional.")}
        if "approv" in lowered or "missing" in lowered or "block" in lowered or "why" in lowered:
            return {"intent": "driver_blockers", "reply": _driver_blocker_reply(ctx)}
        if "expir" in lowered:
            return {"intent": "driver_expiry", "reply": _driver_expiry_reply(ctx)}
        if "earn" in lowered or "paid" in lowered or "payout" in lowered or "money" in lowered:
            return {"intent": "driver_earnings", "reply": _driver_earnings_reply(store, ctx)}
        if "online" in lowered or "location" in lowered:
            ref = ctx.get("reference") or "RN-XXXXXX"
            return {"intent": "driver_online",
                    "reply": (f"To go online: open /app on your phone, scroll to 'Operator: "
                              f"share my live location', enter your reference {ref} and tap "
                              "Start sharing. Keep sharing on while you want jobs — dispatch "
                              "matches the nearest approved, online operator, and customers "
                              "only ever see an approximate ~1km area.")}

    # 5) Customer intents.
    if role == "customer":
        if "where" in lowered or "status" in lowered or "my job" in lowered or "booking" in lowered:
            return {"intent": "customer_job", "reply": _customer_job_reply(store, ctx)}
        if "price" in lowered or "cost" in lowered or "how much" in lowered or "quote" in lowered:
            return {"intent": "pricing",
                    "reply": ("Prices are fixed before dispatch: emergency from "
                              f"{gbp(int(TARIFFS['emergency']['min_fare_pence']))} minimum, planned from "
                              f"{gbp(int(TARIFFS['planned']['min_fare_pence']))} minimum, first 5 miles "
                              "included, then a per-mile rate by vehicle class. Get an exact price "
                              "for your vehicle at /request-rescue.")}

    # 6) Staff summary.
    if role == "staff" and ("summar" in lowered or "exception" in lowered or "health" in lowered):
        open_items = store.list_staff_queue(status="open")
        by_kind: dict[str, int] = {}
        for item in open_items:
            by_kind[item.get("kind") or "?"] = by_kind.get(item.get("kind") or "?", 0) + 1
        legal_open = [e for e in store.list_legal_entries() if e.get("status") in ("open", "in_progress")]
        return {"intent": "staff_summary",
                "reply": (f"{len(open_items)} open exception(s): "
                          + (", ".join(f"{k} × {v}" for k, v in sorted(by_kind.items())) or "none")
                          + f". Legal log: {len(legal_open)} open item(s). "
                          "Routine approvals, dispatch and suspensions are automated and "
                          "never wait here — this view is exceptions only.")}

    # 7) Fallback menu.
    if role == "driver":
        menu = ("I can help with: why you're not approved yet and exactly what's missing, "
                "what's expiring, how to go online, your earnings, and your document "
                "upload link. Ask me any of those.")
    elif role == "customer":
        menu = ("I can help with: your booking status, prices, cancellation and "
                "attendance fees, and raising a complaint or dispute. Ask me any of those.")
    elif role == "staff":
        menu = "I can summarise the exceptions view and the legal log — try 'summary'."
    else:
        menu = ("I can help with prices, cancellation and attendance fees, and how "
                "Rescue Now works. For your own bookings, log in and ask me there.")
    return {"intent": "fallback", "reply": menu}


def llm_chat_reply(store: Any, ctx: dict[str, Any], message: str) -> Optional[str]:
    """Mode 1: Gemini answer grounded ONLY in the caller's own context.
    Returns None on any failure so the caller falls back to mode 2."""
    api_key = os.environ.get("AI_CHAT_API_KEY", "").strip()
    if not api_key:
        return None
    model = (os.environ.get("AI_CHAT_MODEL") or os.environ.get("GEMINI_MODEL")
             or "gemini-2.0-flash")
    safe_ctx = {
        "role": ctx.get("role"),
        "driver": ({k: ctx["driver"].get(k) for k in
                    ("name", "verification_status", "licence_expiry", "is_online", "vehicles")}
                   if ctx.get("driver") else None),
        "evaluation_blockers": (ctx.get("evaluation") or {}).get("blockers"),
        "customer_jobs": [{k: j.get(k) for k in
                           ("status", "pickup_location", "dropoff_location", "created_at")}
                          for j in (ctx.get("customer_jobs") or [])][:5],
        "tariffs": {name: {k: v for k, v in t.items() if k.endswith("_pence")}
                    for name, t in TARIFFS.items()},
    }
    prompt = (
        "You are the Rescue Now in-platform assistant. Answer using ONLY the "
        "context JSON below (the caller's own records and public platform "
        "facts). Never invent data, never say 'verified' or 'guaranteed' — "
        "the platform wording is 'checked and approved'. Explain the "
        "platform's own processes only; give no legal advice. Context: "
        + json.dumps(safe_ctx, default=str)
        + "\n\nUser: " + message)
    try:
        import httpx
        resp = httpx.post(
            f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
            params={"key": api_key},
            json={"contents": [{"parts": [{"text": prompt}]}]},
            timeout=20.0)
        if resp.status_code != 200:
            return None
        data = resp.json()
        parts = (data.get("candidates") or [{}])[0].get("content", {}).get("parts", [])
        text = "".join(p.get("text", "") for p in parts).strip()
        return text or None
    except Exception:
        logger.exception("AI chat LLM call failed; falling back to deterministic mode")
        return None


CHAT_PANEL_HTML = """
<div class="card" id="rn-chat">
  <h2 style="margin-top:0">Rescue Now assistant</h2>
  <div id="rn-chat-log" style="max-height:260px;overflow:auto;font-size:14px"></div>
  <label for="rn-chat-input">Ask about your bookings, documents, fees or earnings</label>
  <input id="rn-chat-input" autocomplete="off" placeholder="Type your question…">
  <button type="button" id="rn-chat-send">Send</button>
  <div class="hint">Answers come from your own Rescue Now records. Anything legal or a
  formal claim is logged for the team — the assistant can't give legal advice.</div>
</div>
<script>
(function(){
  const log=document.getElementById('rn-chat-log'), input=document.getElementById('rn-chat-input');
  function add(who,text){const d=document.createElement('div');
    d.style.margin='8px 0'; d.innerHTML='<strong></strong> <span></span>';
    d.querySelector('strong').textContent=who; d.querySelector('span').textContent=text;
    log.appendChild(d); log.scrollTop=log.scrollHeight;}
  async function send(){
    const msg=input.value.trim(); if(!msg) return; input.value='';
    add('You', msg);
    try{
      const r=await fetch('/chat/message',{method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({message:msg})});
      const d=await r.json().catch(()=>({}));
      add('Assistant', d.reply||'Sorry — I could not answer that just now.');
    }catch(e){ add('Assistant','Sorry — I could not answer that just now.'); }
  }
  document.getElementById('rn-chat-send').addEventListener('click',send);
  input.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();send();}});
})();
</script>
"""


# --------------------------------------------------------------------------
# Supabase store
# --------------------------------------------------------------------------

class SupabaseStore:
    persistence = "supabase"

    def __init__(self, url: str, key: str) -> None:
        from supabase import create_client  # imported lazily

        self.client = create_client(url, key)

    def _rows(self, table: str, **filters: Any) -> list[dict[str, Any]]:
        query = self.client.table(table).select("*")
        for col, val in filters.items():
            query = query.eq(col, val)
        res = query.execute()
        return list(res.data or [])

    def _row(self, table: str, **filters: Any) -> Optional[dict[str, Any]]:
        rows = self._rows(table, **filters)
        return rows[0] if rows else None

    def _insert(self, table: str, row: dict[str, Any]) -> dict[str, Any]:
        res = self.client.table(table).insert(row).execute()
        return res.data[0] if res.data else row

    def _update(self, table: str, key_col: str, key: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        if not fields:
            return self._row(table, **{key_col: key})
        res = self.client.table(table).update(fields).eq(key_col, key).execute()
        if not res.data:
            return None
        return self._row(table, **{key_col: key})

    # -- pricing -----------------------------------------------------------
    def get_active_pricing_rule(self) -> dict[str, Any]:
        res = (
            self.client.table("pricing_rules").select("*")
            .eq("is_active", True).order("effective_from", desc=True).limit(1).execute()
        )
        if res.data:
            return _normalise_pricing_rule(res.data[0])
        return dict(DEFAULT_PRICING_RULE)

    # -- users -------------------------------------------------------------
    def find_or_create_customer(self, name: str, phone: str, email: Optional[str]) -> dict[str, Any]:
        existing = self._row("users", phone=phone, role="customer")
        if existing:
            return existing
        return self._insert("users", {
            "id": _new_id(), "name": name, "phone": phone, "role": "customer", "email": email,
        })

    def get_user(self, user_id: str) -> Optional[dict[str, Any]]:
        return self._row("users", id=user_id)

    # -- service areas -----------------------------------------------------
    def find_service_area(self, name: str) -> Optional[dict[str, Any]]:
        res = self.client.table("service_areas").select("*").ilike("name", name).limit(1).execute()
        return res.data[0] if res.data else None

    def list_service_areas(self) -> list[dict[str, Any]]:
        return self._rows("service_areas", is_active=True)

    # -- drivers -----------------------------------------------------------
    def create_driver(self, user: dict[str, Any], profile: dict[str, Any],
                      vehicles: list[dict[str, Any]]) -> dict[str, Any]:
        self._insert("users", user)
        self._insert("driver_profiles", profile)
        for v in vehicles:
            self._insert("driver_vehicles", v)
        return self.get_driver(user["id"])  # type: ignore[return-value]

    def get_driver(self, driver_id: str) -> Optional[dict[str, Any]]:
        user = self.get_user(driver_id)
        if user is None or user["role"] != "driver":
            return None
        profile = self._row("driver_profiles", user_id=driver_id)
        vehicles = self._rows("driver_vehicles", driver_id=driver_id)
        return _driver_view(user, profile, vehicles)

    def list_drivers(self, *, verification_status=None, is_online=None,
                     service_area_id=None, vehicle_type=None,
                     limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        profiles = self._rows("driver_profiles")
        users = {u["id"]: u for u in self._rows("users", role="driver")}
        vehicles_by_driver: dict[str, list[dict[str, Any]]] = {}
        for v in self._rows("driver_vehicles"):
            vehicles_by_driver.setdefault(v["driver_id"], []).append(v)
        out = []
        for p in profiles:
            user = users.get(p["user_id"])
            if user is None:
                continue
            if verification_status and p.get("verification_status") != verification_status:
                continue
            if is_online is not None and bool(p.get("is_online")) != is_online:
                continue
            if service_area_id and p.get("service_area_id") != service_area_id:
                continue
            vehicles = vehicles_by_driver.get(p["user_id"], [])
            if vehicle_type and not any(
                v.get("vehicle_type") == vehicle_type and v.get("is_active") for v in vehicles
            ):
                continue
            out.append(_driver_view(user, p, vehicles))
        out.sort(key=lambda d: d.get("created_at") or "")
        return out[offset:offset + limit], len(out)

    def update_driver(self, driver_id: str, profile_fields: dict[str, Any],
                      user_fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        if user_fields:
            self._update("users", "id", driver_id, user_fields)
        if profile_fields:
            self._update("driver_profiles", "user_id", driver_id, profile_fields)
        return self.get_driver(driver_id)


    def find_driver_by_phone(self, phone: str) -> Optional[dict[str, Any]]:
        target = _normalise_phone(phone)
        for u in self._rows("users", role="driver"):
            if _normalise_phone(u.get("phone") or "") == target:
                return self.get_driver(u["id"])
        return None

    def create_operator_signup(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("operator_signups", row)

    def list_operator_signups(self, *, limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        res = (
            self.client.table("operator_signups").select("*", count="exact")
            .order("created_at", desc=True).range(offset, offset + limit - 1).execute()
        )
        return list(res.data or []), int(res.count or 0)

    def find_signup_by_reference(self, reference: str) -> Optional[dict[str, Any]]:
        return self._row("operator_signups", reference=reference.strip().upper())

    def add_driver_document(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("driver_documents", row)

    def list_driver_documents(self, driver_id: str) -> list[dict[str, Any]]:
        return self._rows("driver_documents", driver_id=driver_id)

    def store_document_bytes(self, path: str, data: bytes, content_type: str) -> str:
        self.client.storage.from_("driver-documents").upload(
            path, data, {"content-type": content_type, "upsert": "true"}
        )
        return path

    def document_signed_url(self, path: str) -> Optional[str]:
        try:
            res = self.client.storage.from_("driver-documents").create_signed_url(path, 3600)
            return res.get("signedURL") or res.get("signed_url")
        except Exception:
            logger.exception("signed url failed for %s", path)
            return None


    # -- jobs & quotes -----------------------------------------------------
    def create_job(self, job: dict[str, Any]) -> dict[str, Any]:
        row = {k: v for k, v in job.items() if v is not None or k in ("driver_id", "quote_id")}
        self._insert("jobs", row)
        return self.get_job(job["id"])  # type: ignore[return-value]

    def get_job(self, job_id: str) -> Optional[dict[str, Any]]:
        return self._row("jobs", id=job_id)

    def list_jobs(self, *, status=None, driver_id=None, customer_id=None,
                  limit=100, offset=0) -> tuple[list[dict[str, Any]], int]:
        query = self.client.table("jobs").select("*", count="exact")
        if status:
            query = query.eq("status", status)
        if driver_id:
            query = query.eq("driver_id", driver_id)
        if customer_id:
            query = query.eq("customer_id", customer_id)
        res = query.order("created_at", desc=True).range(offset, offset + limit - 1).execute()
        return list(res.data or []), int(res.count or 0)

    def update_job(self, job_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        return self._update("jobs", "id", job_id, fields)

    # Columns added by migrations/003_quote_weather_uplift.sql. Until that
    # migration is applied to Supabase, an insert naming them fails — so
    # create_quote retries without them (see below).
    WEATHER_QUOTE_COLUMNS = ("weather_uplift_pence", "weather_reason", "weather_trigger")

    def create_quote(self, quote: dict[str, Any]) -> dict[str, Any]:
        try:
            self._insert("quotes", quote)
        except Exception as exc:
            stripped = {k: v for k, v in quote.items()
                        if k not in self.WEATHER_QUOTE_COLUMNS}
            if len(stripped) == len(quote):
                raise  # no weather columns to drop — a genuine failure
            logger.warning(
                "quotes insert with weather columns failed (%s); retrying "
                "without them — migration 003 may not be applied yet", exc)
            self._insert("quotes", stripped)
        stored = self.get_quote(quote["id"])
        if stored is None:
            return quote
        # Pre-migration the stored row has no weather columns; fill them back
        # from the computed quote so the response keeps the itemised uplift.
        # Totals were persisted either way, so amounts are unaffected.
        for col in self.WEATHER_QUOTE_COLUMNS:
            stored.setdefault(col, quote.get(col))
        return stored

    def get_quote(self, quote_id: str) -> Optional[dict[str, Any]]:
        return self._row("quotes", id=quote_id)

    def update_quote_status(self, quote_id: str, status: str) -> Optional[dict[str, Any]]:
        return self._update("quotes", "id", quote_id, {"status": status})

    def add_event(self, event: dict[str, Any]) -> None:
        try:
            self._insert("job_events", event)
        except Exception:  # timeline is best-effort, never fail the job write
            logger.exception("job_events insert failed for job %s", event.get("job_id"))

    def list_events(self, job_id: str) -> list[dict[str, Any]]:
        res = (
            self.client.table("job_events").select("*").eq("job_id", job_id)
            .order("created_at").execute()
        )
        return list(res.data or [])

    # -- payments ----------------------------------------------------------
    def create_payment(self, payment: dict[str, Any]) -> dict[str, Any]:
        return self._insert("payments", payment)

    def list_payments(self, job_id: str) -> list[dict[str, Any]]:
        res = (
            self.client.table("payments").select("*").eq("job_id", job_id)
            .order("created_at").execute()
        )
        return list(res.data or [])

    def all_payments(self) -> list[dict[str, Any]]:
        return self._rows("payments")

    def get_payment_by_intent(self, intent_id: str) -> Optional[dict[str, Any]]:
        return self._row("payments", provider_payment_intent_id=intent_id)

    def update_payment(self, payment_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        return self._update("payments", "id", payment_id, fields)

    def all_jobs(self) -> list[dict[str, Any]]:
        return self._rows("jobs")

    def count_drivers(self, *, verification_status=None, is_online=None) -> int:
        _, total = self.list_drivers(verification_status=verification_status, is_online=is_online, limit=0)
        return total

    # -- accounts (Phase 1 portals) -----------------------------------------
    def create_account(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("accounts", row)

    def find_account_by_email(self, email: str) -> Optional[dict[str, Any]]:
        for row in self._rows("accounts"):
            if (row.get("email") or "").lower() == email.strip().lower():
                return row
        return None

    def find_account_by_user_id(self, user_id: str) -> Optional[dict[str, Any]]:
        return self._row("accounts", user_id=user_id)

    def get_account(self, account_id: str) -> Optional[dict[str, Any]]:
        return self._row("accounts", id=account_id)

    def update_account(self, account_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        fields = dict(fields)
        fields["updated_at"] = _now_iso()
        return self._update("accounts", "id", account_id, fields)

    def find_user_by_email(self, email: str, role: Optional[str] = None) -> Optional[dict[str, Any]]:
        for row in self._rows("users"):
            if (row.get("email") or "").lower() != email.strip().lower():
                continue
            if role and row.get("role") != role:
                continue
            return row
        return None

    def find_customer_by_phone(self, phone: str) -> Optional[dict[str, Any]]:
        target = _normalise_phone(phone)
        for row in self._rows("users", role="customer"):
            if _normalise_phone(row.get("phone") or "") == target:
                return row
        return None

    # -- automation records (Phase 2) ---------------------------------------
    def add_verification_check(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("verification_checks", row)

    def list_verification_checks(self, *, driver_id: Optional[str] = None,
                                 limit: int = 50) -> list[dict[str, Any]]:
        rows = self._rows("verification_checks", **({"driver_id": driver_id} if driver_id else {}))
        rows.sort(key=lambda r: r.get("created_at") or "", reverse=True)
        return rows[:limit]

    def create_offer(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("dispatch_offers", row)

    def get_offer(self, offer_id: str) -> Optional[dict[str, Any]]:
        return self._row("dispatch_offers", id=offer_id)

    def list_offers(self, job_id: str) -> list[dict[str, Any]]:
        rows = self._rows("dispatch_offers", job_id=job_id)
        rows.sort(key=lambda r: r.get("created_at") or "")
        return rows

    def update_offer(self, offer_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        return self._update("dispatch_offers", "id", offer_id, fields)

    def enqueue_staff_item(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("staff_queue", row)

    def list_staff_queue(self, *, status: Optional[str] = None) -> list[dict[str, Any]]:
        rows = self._rows("staff_queue", **({"status": status} if status else {}))
        rows.sort(key=lambda r: r.get("created_at") or "", reverse=True)
        return rows

    def resolve_staff_item(self, item_id: str) -> Optional[dict[str, Any]]:
        return self._update("staff_queue", "id", item_id,
                            {"status": "resolved", "resolved_at": _now_iso()})

    def notify_operator(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("operator_notifications", row)

    def list_notifications(self, driver_id: str, *, unread_only: bool = False) -> list[dict[str, Any]]:
        rows = self._rows("operator_notifications", driver_id=driver_id)
        if unread_only:
            rows = [r for r in rows if not r.get("read_at")]
        rows.sort(key=lambda r: r.get("created_at") or "", reverse=True)
        return rows

    def mark_notifications_read(self, driver_id: str) -> None:
        for row in self.list_notifications(driver_id, unread_only=True):
            self._update("operator_notifications", "id", row["id"], {"read_at": _now_iso()})

    def add_legal_entry(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("legal_log", row)

    def get_legal_entry(self, entry_id: str) -> Optional[dict[str, Any]]:
        return self._row("legal_log", id=entry_id)

    def list_legal_entries(self) -> list[dict[str, Any]]:
        rows = self._rows("legal_log")
        rows.sort(key=lambda r: r.get("created_at") or "", reverse=True)
        return rows

    def update_legal_entry(self, entry_id: str, fields: dict[str, Any]) -> Optional[dict[str, Any]]:
        fields = dict(fields)
        fields["updated_at"] = _now_iso()
        return self._update("legal_log", "id", entry_id, fields)

    def add_chat_message(self, row: dict[str, Any]) -> dict[str, Any]:
        return self._insert("chat_transcripts", row)

    def list_chat_messages(self, *, account_id: Optional[str] = None,
                           limit: int = 50) -> list[dict[str, Any]]:
        rows = self._rows("chat_transcripts", **({"account_id": account_id} if account_id else {}))
        rows.sort(key=lambda r: r.get("created_at") or "", reverse=True)
        return rows[:limit]

    def read_document_bytes(self, path: str) -> Optional[bytes]:
        try:
            return self.client.storage.from_("driver-documents").download(path)
        except Exception:
            logger.exception("document download failed for %s", path)
            return None


def build_store(db_path: Optional[str] = None) -> Any:
    url = os.environ.get("SUPABASE_URL")
    key = os.environ.get("SUPABASE_KEY")
    if url and key:
        logger.info("Using Supabase persistence")
        return SupabaseStore(url, key)
    logger.info("Using SQLite persistence")
    return SQLiteStore(db_path or os.environ.get("RESCUENOW_DB_PATH", DEFAULT_DB_PATH))


# --------------------------------------------------------------------------
# Request models
# --------------------------------------------------------------------------

class ExtraIn(BaseModel):
    label: str = Field(min_length=1, max_length=80)
    amount_pence: int = Field(ge=0, le=1_000_000)


class CustomerIn(BaseModel):
    name: str = Field(min_length=1, max_length=120)
    phone: str = Field(min_length=5, max_length=30)
    email: Optional[str] = Field(default=None, max_length=200)


class QuoteIn(BaseModel):
    tariff: str = "emergency"  # emergency | planned
    request_type: Optional[str] = None
    vehicle_class: str = "car"
    vehicle_type: Optional[str] = None  # alias sent by the FlutterFlow app
    distance_miles: Optional[float] = Field(default=None, ge=0, le=2000)
    pickup_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    pickup_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    dropoff_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    dropoff_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    pickup_location: Optional[str] = Field(default=None, max_length=300)
    dropoff_location: Optional[str] = Field(default=None, max_length=300)
    pickup_postcode: Optional[str] = Field(default=None, max_length=12)
    dropoff_postcode: Optional[str] = Field(default=None, max_length=12)
    scheduled_at: Optional[datetime] = None
    out_of_hours: Optional[bool] = None
    extras: list[ExtraIn] = Field(default_factory=list)
    customer: Optional[CustomerIn] = None


class JobIn(BaseModel):
    quote_id: Optional[str] = None
    job_id: Optional[str] = None  # confirm an existing quoted job
    customer: Optional[CustomerIn] = None
    customer_id: Optional[str] = None
    vehicle_class: str = "car"
    vehicle_type: Optional[str] = None  # alias sent by the FlutterFlow app
    vehicle_registration: Optional[str] = Field(default=None, max_length=20)
    tariff: str = "emergency"
    request_type: Optional[str] = None
    job_type: str = "breakdown"
    pickup_location: Optional[str] = Field(default=None, max_length=300)
    dropoff_location: Optional[str] = Field(default=None, max_length=300)
    pickup_postcode: Optional[str] = Field(default=None, max_length=12)
    dropoff_postcode: Optional[str] = Field(default=None, max_length=12)
    pickup_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    pickup_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    dropoff_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    dropoff_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    distance_miles: Optional[float] = Field(default=None, ge=0, le=2000)
    scheduled_at: Optional[datetime] = None
    out_of_hours: Optional[bool] = None
    extras: list[ExtraIn] = Field(default_factory=list)
    issue_description: Optional[str] = Field(default=None, max_length=2000)
    access_notes: Optional[str] = Field(default=None, max_length=1000)


class JobPatch(BaseModel):
    status: Optional[str] = None
    driver_id: Optional[str] = None
    cancellation_reason: Optional[str] = Field(default=None, max_length=500)
    cancelled_by: Optional[str] = None
    customer_notes: Optional[str] = Field(default=None, max_length=2000)
    access_notes: Optional[str] = Field(default=None, max_length=1000)
    scheduled_at: Optional[datetime] = None


class WeatherOverrideIn(BaseModel):
    mode: str = "auto"  # on | off | auto
    reason: Optional[str] = Field(default=None, max_length=200)


class DriverVehicleIn(BaseModel):
    vehicle_type: str
    registration: str = Field(min_length=2, max_length=20)
    make: Optional[str] = Field(default=None, max_length=60)
    model: Optional[str] = Field(default=None, max_length=60)
    max_payload_kg: Optional[int] = Field(default=None, gt=0, le=50000)
    max_length_m: Optional[float] = Field(default=None, gt=0, le=30)
    has_winch: bool = False
    low_clearance_capable: bool = False
    mot_expiry: Optional[str] = None
    insurance_expiry: Optional[str] = None


class DriverIn(BaseModel):
    name: str = Field(min_length=1, max_length=120)
    phone: str = Field(min_length=5, max_length=30)
    email: Optional[str] = Field(default=None, max_length=200)
    licence_categories: list[str] = Field(default_factory=list)
    licence_expiry: Optional[str] = None
    service_area: Optional[str] = Field(default=None, max_length=120)  # area name
    service_area_id: Optional[str] = None
    base_postcode: Optional[str] = Field(default=None, max_length=12)  # accepted, not stored (no column)
    base_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    base_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    service_radius_km: int = Field(default=25, gt=0, le=500)
    is_online: bool = False
    vehicles: list[DriverVehicleIn] = Field(default_factory=list)


class DriverPatch(BaseModel):
    is_online: Optional[bool] = None
    verification_status: Optional[str] = None
    service_radius_km: Optional[int] = Field(default=None, gt=0, le=500)
    service_area_id: Optional[str] = None
    base_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    base_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    current_lat: Optional[float] = Field(default=None, ge=-90, le=90)
    current_lng: Optional[float] = Field(default=None, ge=-180, le=180)
    payouts_enabled: Optional[bool] = None
    is_active: Optional[bool] = None


class RescueRequestIn(BaseModel):
    """Public customer rescue request (emergency or planned movement).
    Creates a customer + priced job in `requested` state for dispatch to
    confirm by phone (card hold + operator assignment happen off-page)."""
    name: str = Field(min_length=2, max_length=120)
    phone: str = Field(min_length=7, max_length=30)
    email: Optional[str] = Field(default=None, max_length=200)
    request_type: str = "emergency"  # emergency | planned
    job_type: str = "breakdown"      # breakdown | accident | no_start | transport_move
    vehicle_class: str = "car"
    vehicle_registration: Optional[str] = Field(default=None, max_length=20)
    pickup_location: str = Field(min_length=3, max_length=300)
    pickup_postcode: Optional[str] = Field(default=None, max_length=12)
    dropoff_location: str = Field(min_length=3, max_length=300)
    dropoff_postcode: Optional[str] = Field(default=None, max_length=12)
    distance_miles: float = Field(ge=0, le=2000)
    scheduled_at: Optional[datetime] = None
    issue_description: Optional[str] = Field(default=None, max_length=2000)
    # Mandatory photo evidence (Mario, 15 Dec 2026): at least one photo of
    # the vehicle/event, AI-described into issue_description, client-edited.
    photo_count: int = Field(default=0, ge=0, le=4)
    photo_described: bool = False
    # Triage — honest answers protect the customer's price (misdescription
    # triggers the £75 attendance fee, stated on the page).
    rolls_freely: Optional[bool] = None
    wheels_attached: Optional[bool] = None
    multistorey_or_underground: Optional[bool] = None
    has_keys: Optional[bool] = None
    accident_damage_affects_loading: Optional[bool] = None
    consent: bool = False
    # Client-operator contract e-signature (typed name = signature).
    contract_accepted: bool = False
    contract_signature_name: Optional[str] = Field(default=None, max_length=120)
    website: Optional[str] = Field(default=None, max_length=200)  # honeypot


class OperatorSignupIn(BaseModel):
    """Public operator self-registration. Creates a pending driver only;
    dispatch stays blocked until documents are verified and Mario approves."""
    name: str = Field(min_length=2, max_length=120)
    phone: str = Field(min_length=7, max_length=30)
    email: Optional[str] = Field(default=None, max_length=200)
    base_area: str = Field(min_length=2, max_length=80)  # town / postcode area
    service_radius_miles: int = Field(default=30, ge=5, le=200)
    hours_text: Optional[str] = Field(default=None, max_length=200)
    licence_categories: list[str] = Field(default_factory=list, max_length=8)
    licence_expiry: Optional[str] = None
    hire_reward_expiry: Optional[str] = None
    vehicles_carried_limit_gbp: Optional[int] = Field(default=None, ge=0, le=10_000_000)
    declares_hire_reward: bool = False
    vehicle_type: str = "flatbed"
    vehicle_make: Optional[str] = Field(default=None, max_length=60)
    vehicle_model: Optional[str] = Field(default=None, max_length=60)
    registration: str = Field(min_length=2, max_length=20)
    mot_expiry: Optional[str] = None
    max_payload_kg: Optional[int] = Field(default=None, gt=0, le=50000)
    has_winch: bool = False
    has_jump_pack: bool = False
    has_straps: bool = False
    has_skates: bool = False
    motorway_work: bool = False
    consent: bool = False
    # Standing client-operator contract e-signature (typed name).
    contract_accepted: bool = False
    contract_signature_name: Optional[str] = Field(default=None, max_length=120)
    invite_code: Optional[str] = Field(default=None, max_length=40)
    website: str = Field(default="", max_length=200)  # honeypot: humans leave blank


class ContractAcceptIn(BaseModel):
    """Operator per-job acceptance of the client-operator contract."""
    job_reference: str = Field(min_length=4, max_length=40)
    token: Optional[str] = Field(default=None, max_length=200)
    operator_reference: str = Field(min_length=4, max_length=40)
    phone: str = Field(min_length=7, max_length=30)
    signature_name: str = Field(min_length=2, max_length=120)
    accepted: bool = False


class PaymentIn(BaseModel):
    amount_pence: int = Field(gt=0, le=10_000_000)
    method: str = Field(default="manual", max_length=40)  # stored as provider
    status: str = "captured"
    tip_pence: int = Field(default=0, ge=0, le=1_000_000)
    provider_payment_intent_id: Optional[str] = Field(default=None, max_length=200)
    refunded_pence: int = Field(default=0, ge=0, le=10_000_000)


class CheckoutIn(BaseModel):
    # Optional override; default is the job's exact quoted total.
    amount_pence: Optional[int] = Field(default=None, gt=0, le=10_000_000)
    tariff: Optional[str] = Field(default=None, max_length=20)


class CaptureIn(BaseModel):
    # completed | cancelled_en_route | attended_misdescribed | cancelled_free
    outcome: str = Field(max_length=40)
    tariff: Optional[str] = Field(default=None, max_length=20)



class PhotoIn(BaseModel):
    mime_type: str = Field(max_length=40)
    data_base64: str = Field(min_length=100, max_length=6_000_000)


class PhotoDescribeIn(BaseModel):
    photos: list[PhotoIn] = Field(min_length=1, max_length=4)
    context: Optional[str] = Field(default=None, max_length=500)


class PhotoDescribeOut(BaseModel):
    vehicle_identification: str = ""
    registration_visible: Optional[str] = None
    damage_description: str = ""
    event_description: str = ""
    safety_notes: str = ""
    suggested_description: str = ""
    confidence: str = "low"
    uncertainties: list[str] = Field(default_factory=list)


PHOTO_MIMES = ("image/jpeg", "image/png", "image/webp")
_photo_rate: dict[str, list[float]] = {}


def call_gemini_photo_describe(photos: list[PhotoIn], context: Optional[str]) -> PhotoDescribeOut:
    """Gemini Flash multimodal. Honest AI: visible evidence only."""
    key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not key:
        raise HTTPException(status_code=503, detail={
            "error": "photo_ai_unavailable",
            "message": "Photo description is not switched on yet — your photo is still required; please type the description yourself and dispatch will check it against your photo."})
    prompt = (
        "You describe a vehicle recovery/breakdown event from customer photos for Rescue Now dispatch. "
        "Return ONLY JSON with keys: vehicle_identification (make/model/body/colour if visible, else 'not identifiable'), "
        "registration_visible (exact plate text ONLY if clearly legible, else null — never guess characters), "
        "damage_description (visible damage only), event_description (situation: where vehicle is, road/car park/driveway, "
        "access, loading obstacles, location clues visible), safety_notes (visible hazards), "
        "suggested_description (one ready-to-send paragraph combining identification, damage, situation and access, "
        "written as the customer), confidence (high|medium|low), uncertainties (list of what cannot be seen/confirmed). "
        "Rules: describe ONLY what is visible. Never invent registration, damage, cause of breakdown, or location. "
        "If unsure, say so in uncertainties and lower confidence."
        + (f" Customer context: {context}" if context else ""))
    parts: list[dict[str, Any]] = [{"text": prompt}]
    for ph in photos:
        parts.append({"inline_data": {"mime_type": ph.mime_type, "data": ph.data_base64}})
    import httpx
    models: list[str] = []
    for m in [os.environ.get("GEMINI_MODEL", "").strip(),
              "gemini-2.5-flash", "gemini-2.0-flash",
              "gemini-flash-latest", "gemini-1.5-flash"]:
        if m and m not in models:
            models.append(m)
    payload = {"contents": [{"parts": parts}],
               "generationConfig": {"responseMimeType": "application/json", "temperature": 0.2}}
    last_exc: Optional[Exception] = None
    attempts: list[dict[str, Any]] = []
    for model in models:
        try:
            r = httpx.post(
                f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
                headers={"x-goog-api-key": key, "Content-Type": "application/json"},
                json=payload, timeout=45)
            logger.info("photo-describe model=%s status=%s", model, r.status_code)
            attempts.append({"model": model, "status": r.status_code})
            if r.status_code == 404:
                last_exc = httpx.HTTPStatusError(
                    f"model {model} not found", request=r.request, response=r)
                continue
            r.raise_for_status()
            text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
            return PhotoDescribeOut.model_validate(json.loads(text))
        except HTTPException:
            raise
        except Exception as exc:  # noqa: BLE001 - typed 502 below
            last_exc = exc
            logger.exception("photo-describe vision call failed model=%s", model)
            break
    logger.error("photo-describe all models failed: %r", last_exc)
    raise HTTPException(status_code=502, detail={
        "error": "photo_ai_failed", "attempts": attempts,
        "message": "We could not describe that photo automatically — your photo is still required; please type the description yourself."})



# --- Rescue Now logo (hand-coded SVG, no external assets) ------------------
# Motif: amber location pin with a white tow hook inside, over a road swoosh,
# on a dark-navy rounded square. Bold shapes so it stays readable at 16px.
LOGO_SVG = """<svg class="rn-logo" width="44" height="44" viewBox="0 0 64 64" role="img" aria-label="Rescue Now logo" style="flex:none;border-radius:11px;vertical-align:middle"><defs><linearGradient id="rnbg" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#1e344d"/><stop offset="1" stop-color="#0f2a44"/></linearGradient><linearGradient id="rnpin" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#ffb400"/><stop offset="1" stop-color="#e8590c"/></linearGradient></defs><rect x="1" y="1" width="62" height="62" rx="14" fill="url(#rnbg)"/><path d="M32 7c-8.8 0-15 6.4-15 14.6C17 32.4 32 50 32 50s15-17.6 15-28.4C47 13.4 40.8 7 32 7z" fill="url(#rnpin)"/><circle cx="32" cy="22.5" r="9.5" fill="#0f2a44"/><path d="M27.5 28.5V17h9.5v5.5" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/><path d="M37 22.5a4.2 4.2 0 1 1-4.2 4.2" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round"/><path d="M9 55.5Q32 49.5 55 55.5" fill="none" stroke="#ffb400" stroke-width="2.6" stroke-linecap="round"/><path d="M21 55.8h4M30 54.9h4M39 55.8h4" stroke="#fff" stroke-width="1.8" stroke-linecap="round"/></svg>"""

FAVICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><defs><linearGradient id="b" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#1e344d"/><stop offset="1" stop-color="#0f2a44"/></linearGradient><linearGradient id="p" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#ffb400"/><stop offset="1" stop-color="#e8590c"/></linearGradient></defs><rect x="1" y="1" width="62" height="62" rx="14" fill="url(#b)"/><path d="M32 7c-8.8 0-15 6.4-15 14.6C17 32.4 32 50 32 50s15-17.6 15-28.4C47 13.4 40.8 7 32 7z" fill="url(#p)"/><circle cx="32" cy="22.5" r="9.5" fill="#0f2a44"/><path d="M27.5 28.5V17h9.5v5.5" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/><path d="M37 22.5a4.2 4.2 0 1 1-4.2 4.2" fill="none" stroke="#fff" stroke-width="3" stroke-linecap="round"/><path d="M9 55.5Q32 49.5 55 55.5" fill="none" stroke="#ffb400" stroke-width="2.6" stroke-linecap="round"/><path d="M21 55.8h4M30 54.9h4M39 55.8h4" stroke="#fff" stroke-width="1.8" stroke-linecap="round"/></svg>"""


# PWA icons (same motif as the app icons; embedded so no static files).
ICON_192_WEBP_B64 = (
    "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"
    "6u/l/wGRGqEIK8jGaQAAAABJRU5ErkJggg=="
)
ICON_512_WEBP_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAYAAAD0eNT6AAAACXBIWXMAAC4jAAAuIwF4pT92AAAgAElEQVR4nOxdB3xUVfaeZFIg"
    "obckUwKEQCBtMiUJCSQBUqcmWLCsva1YsDcsgNKL9KKoNBUrYndt6+7q7rqubV3dov4tq65lLZBCyiTf/3fuey8JiBrITN6bmXP3"
    "d3YAYTJz73nnfOc75ep0vHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9evAK7onS6"
    "edFCjj9e3ynz5D8TQn+HhfeAdYB1INg6INuceYfYoy47xIsXr6NYUTrdQQ8TCS9evHiF2pKAAoMDXrwOu6K6Ho5fQM1JuYlJuZVj"
    "k/Nq8lOtnnKzw+0z2FxnGPLcV5is7iUmu/M2k821w2hz7TZaPXtMNvdjqfm+J1Pza59i4T1gHWAdOFodMDt8j5us7r0Gm+tBo911"
    "t9Hmustkd6415blvNNhcF5itzhNMNne12eYuSbJUZyWmFY3S6XRk034ZGDBjwCuC1i8pfdTwjAqDMddVaLB6TkixOucbbJ4dqQ7f"
    "M6kO31/NDt8nJrvnQGp+LUYX1ElSOFPIGPlV+bUkx7DwHrAOsA70UgcOb1+U3yu2yOzwdpjtnm9NDt97qQ7f7812zx6Dzb3OZHVe"
    "ZLZ7qox5VZbBlrIhvQ6GePEKmdWl1D9aIyZWpyRbXaXGPPclJrtnu9lR+2Kqw/tvs93TMrqguyMnoYesFqMdPqQ6vEh1eDpkaRdi"
    "9/hZeA9YB1gH+kgHJLvTaYe8JBid7xNgoLvtIpCQml8Hs92zL9Xhe8tk9zxutLmWGe3u4wgUmEyT+/8kIOAUKK+QzOFLUf5BKyWz"
    "ItVod7mNVvcCs937VKrD936q3dd2UBRfUIdU4eQ9HeIhO+iBEw9Z58PGwnvAOsA6oCEdkG2TsFvdbRf9GSTmsht7UDCTQMH+VLv3"
    "NbPdfY/J5rzQ4HAVj8wsG9BlS5V1eJvKi5dG1o8VNMVuTzDl1eSb7N6LTXb3Y6l2z6fd0bHk7L0QD4jysHRD0yy8B6wDrANhpAMK"
    "OFBsHVIdtQexBakOb4vZ7n3TZPfcbnR4jk2yVI/pia3lxUuF1dl+14lWCb0m2ZwzTHbPapNAtt4Dnbmy/FqFupceAkGhqf5QsvAe"
    "sA6wDqgHChS2QAp+RLpTCZDMDs8XJrvnUaPNfZ5hYvmEg+0vZLaVawZ49ekipSPlkxY5fcrlm+yuxWa7941Uh9evFMek5neL8B1e"
    "dvhsaNnZsg6wDvycDnRjCChoGl04s4Psqdnm/Z/J5nnUaHGeOyrHnfYzwRgvXoFeP1YwQ65zgsnmuSrV7nnN7PD6pdxWp9OXlZjp"
    "fDb4bPBZB1gHesEQCHaAwMAYBQw4vF+ZbJ5dBmu1b2haxeDDsAK8eAViHTRlTzc8wzfQYK3xUtGK2e79dgwVtRTUdRzi9Nng8R6w"
    "DrAOsA4EPl0gpQokMCClVW3edww2103J1opJ3Qw3pwd49WLRiMt5XY4/Oa9mpMnquths976lKF9qvqjWp1YYdvps7NnYsw6wDvSd"
    "DnTWDYwuqOsge2xyeH6gwCzJUj1Np9PFyJacgQCvo6f6TdaqdKPNvdBk937YrXKfc/ps7NnYsw6wDmhBB5Q26XyfGFyUmu9tMdnc"
    "zxpsrllJuZWJsilnIMCr51R/cl5Npsnm3mx2+L4hpSKU2VWtqgGlZ+E9YB1gHWAd+BErMNrhE4xAakEdTHbv6wZ7zekHzxbgC4t4"
    "da2DkOHIzKp0k9Wz2uzwfi+hyVrZ8XMFPxsbdjisA6wDIaEDSnpATFCto9//1ZRXfZJudFk/yewTCOBiwUheByHBoWJKn3uF2e75"
    "n+T4fZLj59Y99R9mFt4D1gHWgaNPD1CdAEbn18Fk9fzJmFdznE5XJtUIdF6nziuCVtehD88oHmi0uC9NdXg/OyjiZ8fPBoedDusA"
    "60B4AQFRx1ULo93z9ChrdZHsEDgtECErSq7s1+mO1+lTLFV1Zrv7dam4Tzh+P1P9GnhYWXgPWAdYB4IGBLztcgtho9nq3kh3tMj+"
    "gXwDswFhujoPNym3MtvocO815/vaKUdktnvahbDRYaPDOsA6wDoQ1jpAdt5s9/jNDrL/x8Dk8H6RYnVf1FkfwFcSh9VSrpUkx5+Y"
    "bHNdabb7vqWDNzu85Pj9QiFYeA9YB1gHWAciSQc6yP6LtG/hTBgcnt8mZ9Xky36D2YAwWJ2HaLBWFxltnpfpoKnAT474OzSghCy8"
    "B6wDrAOsA2rpgF1igKURw7X7U/Kct3SOF2Y2ICRX5zxoivoNVtcic35tIzl/KeL3sONng8sGl3WAdYB1AAcBgXxfeyqlBeyeN1Jy"
    "a6ZK7oQ7BUJo0WUQUqHfqJyKHKPd/ZJE9/s68/wsvAesA6wDrAOsA+Yf7YFHSgvQVcT5tQ0pec65uszMOMm38NXD2l5Khb9OF2XK"
    "c55jtnv/J2gdjvrZ2LGxYx1gHWAdOIK0QKpgA2bSNMGnjJMqxgvPwikBbVP+KXbPCIPNfS8hOCru4KifH3o2/KwDrAOsA0fLBowu"
    "PAZGu/e/yWKAEC1OCWiyyn94doXDZPe8TTkcyfFzrp8NHxs+1gHWAdaB3hUJpubXUkqgI9nqXNKVEuAJgprJ9ydbXKcYHb7vUgsU"
    "yp8r/PmhZ8PPOsA6wDoQoE4Bh1ekBIw2z6Om8TOMkg/i+wRUWjL6Sq+JT7E4V5gddR2pjtoOs41aOujAWHgPWAdYB1gHWAcCpgMd"
    "ZpvHP7rgGBitng9GWpxTuoEAcacMrz7x/ZLzH5Q5eZjJ5nlYVPnbxVCfDlZ2NnisA6wDrAOsA0HTARsND6qDyeH7PsnqPKGbT2IQ"
    "EPzV2d8/1mTzvCIof5vHz86fH3g2+qwDrAOsA30GAhw+ai9vNViqr5IjUwYBfeL8M2cUmGyeD+mKR7PNRc6fcjQsvAesA6wDrAOs"
    "A32kA27RZUbXDBsszrU6nT1WdlR8oVCwnH9yTqXT5PB9I6oybW52/vyws8FnHWAdYB1QSwc6RKtgwUyYbO5dKSn2BMlfcYdAwJ1/"
    "iqVmptnu25ea72Pnzw88G33WAdYB1gEt6EAHBaMEAoxW9yODLWVDGAQE2vnnVJ9kdvgaU/Mp/+Ju18Chs/AesA6wDrAOsA5ATglI"
    "IMDuecYwsXw4g4DeL8n559WcbXL4mqV+THb+/MCx0WUdYB1gHdCgDtjc/tR8mhXg/t3IzLJk2Y9xTcBRR/65NWeb7b42qfpSFF2o"
    "f8gsvAesA6wDrAOsA/bDgQCXuEzIaHX/ISmtchSDgKN1/nnOk00Ob4sc+bPzZ4PDBod1gHWAdSA0mICCOioMfC41xz2UQcAROn8T"
    "Ffw5fA1M+2tAmVl4D1gHWAdYB3BUIMDufmx4RvFABgE9dP7JuVU1otqfBi1wzp8NDxse1gHWAdaBUNQBm1QYaLB5HtSNLusnOzqe"
    "GPhTzj8pt7LQLPr8RasfV/urrcAsvAesA6wDrAM4+j0gEHAMpQNu68YCMAjoWtLQhJFZ08cZrZ4PR9OQHzsP+eGHjg0v6wDrAOtA"
    "WOiAn+4PMOS55nUPeHnJLRLUN2myuf9Im8QT/lRXVhbeA9YB1gHWgcDpABWxd5gdPqRYnOcyCOieC8nMjDPY3A9JF/tw5M+Ghw0P"
    "6wDrAOtAuOmAW7qt1uFrTM6ucDEIkGkQo821inIk7PzVVlAW3gPWAdYB1gFzsPbA5m5PddTC7PB+kWSZnhXBIED60gaL6wyiRTop"
    "ElY+NkCsA6wDrAOsA2HdGVAHk83z8rD0gkGyQ4yKwGt9qwpMDt93ot3PxoN+VFdMFt4D1gHWAdYB9AUISC0UlwdtjbRxweKLjsqe"
    "kWS0uv+WWsDX+vIDx0aXdYB1gHUg4nSgna61T8mtuTiCUgFSyx/dnUwDEjjvr7oSsvAesA6wDrAO2Pt6D9wdqQ4vTA7v/pG5FVO7"
    "+8cwn/TnPJ+QD0/544eODW/vdCDVIcloh/sIpevfHs2/7/y3rMOsw6wDOOo9sLnb5XqANwZlVg0L43oACdmMyp6Ra7Z7/yeP+eWi"
    "P3542ID2wMmTw/6xE3bDZPMixerFyNxaDM+pxTAhdRiWXYeh3WQISZYk9Hv6e6NyfRhl8WFEbq30d+T/Lv7uIf+e3k9671qMyKlF"
    "ksUHg40u6fop8MDnys8264D5CMYFG63ujd19ZTgtgWhSUuwJRpvnd4R4mPrnh4MN5E85+4OdqdHuRVKeT3bwXQ59ZE4t0vLdsJRU"
    "obRyOmo8pTj22GKcc4oDV5xrwc0XZ2Hd1eOx/aYxuP8WMx5abMIjS43Yu8KAx29NwTOrk/GbNcl4anUyHl1lwN5lRuxZbMQDC824"
    "Z0EqbpubhuWXT8Tc2Tm48EwbfnVCITy1U1HuLEPh9ApMKnLCaPV2gQQCHgQQcmuRnCc6ew7LHPC58x6wDngO3QMxJMiQW3NiGNYD"
    "SIgm2epaTMN+TDzshx+ACDWCpp9x+BTRUzRPDnSY7OTJoY7NdyF/WgVc3hJceKYVKy7PwD3zR+PpVcn4y5Zh+HBHIvY/HAM8pQOe"
    "keU3OuBZHfCcLM8fhTwnv8ez8vvJ7936WBT+u7sf3rljMF5aPwp7lhhx27XjcMMF2Thp1mTMqJmGvJIqGKxeDO4GDkZafDAeAgq6"
    "AwLTYfaHhfcgEnTARPfeOHww2b3/oZH4suMMByZAQjIjcqpLjHZvk4mKHuyeDuVhZ+E9iCQdMIvcuUzf2z3CKQ7NqROOkiL8iUU1"
    "mF49DbNPt2HDNel4bLkBr24Zhv/e2w8dT8iO+DfdHDs556d1AP23xyXpeEyRKLQ/FgX/o0cv9O+V98NjXT9DgA3lczx/MEhoeTQa"
    "/7czEb9bP0IwCfMuyhTMxOQZ5cLpD+4GbgjwKPtBQvuj9hmx8B6Y1NgDcX0w3RzovjdcagHEFzCZJvc32twvi7uRbW4/P2D8gEWi"
    "wzc73EjK8wrHNzirDkarB0XlM3DSCZOx5NJJeHx5Cv5+12A0PaI/OIL/jexwZefe3alLDlp20opzDqLQz1AAAf3sdgUsyJ9DgIQn"
    "ZFDS/fM/rcM398fj1c3DsGt+Kq75dS6c3hJMKq4RAIgAATEfVFfAYEB9vWXxqLUHHaZ8H0blVZ8kPOjxIZ0KkD58itV9jZmcv93d"
    "zorFD1ekRfnk2MjBDc+tFfn6Y44pxqorMkSE/N2DcV2UPTnLZ2QH+phOOFXh5GVHH2znHliQ0AVSOoFBd9bgWR38T0ThH9sGitqE"
    "q8/LxfSaMowrdMkFiLVI6sYOMDOgvl6zeIK/B5QKyK+lVNm/RkysTgnhVEBX1b/R7v3WzNQ/P0BhbESkfL7krIw2r3D2RHUTxV1W"
    "PQ03zM7GEytS8NGuBODJbjl6+jVF04/qOp19J93enXIPZelMSdD3lEHBo/J/e6YL+BzYG403bx+CO28Yi5NnFSJnalUnOzAqz9cF"
    "BjRw3iy8B6YgpwKM9tDuChD0v9HqfoSpf35Ywj3ap9cRFp+g9sfku1HtLsWiOZPw0rqRqN8TIxx+x7NyFEyOcG8U/HtlR/hY5Er7"
    "Xl3XPiiAQN6nT3YliO6FX59mh7W0UmpXzKlDcndmQAM6wMJ7YArsHkg1cg5va5KlarrkTkMpFSDnLZJzq47loj9+OMI52qf2PBGh"
    "WnworZqOW+Zk4i+bh4pCuM7CuMelCL9tL0X4XdGw2s5XK9JVtCiBgTYFEBBYoj18Rocv7u2HhxcbcfYpDkwqrpaKJnMFVcopAg08"
    "EyzBYAHqYLC7X9TpdLGhVBQoPiTdcmS0ul83F9SKvAYrCD8k4eL46dfD5Wg0r7QSF55hxdMrk7GfIv1ndeigKPZxidJvE/n7g50c"
    "S8/2QOyfDJo6wcDTOny4YwC2zE2DxzdVnAWBAWYF1H8+WDwB3gOpHsBgcZ4ZQgWBcs+/3X2FmXr+ufCPH4wwcfxUoU7RPlXy13hK"
    "cMf1Y/H5Pf26ivgePziCFcIOv3d7IO/jj8DAb6R2wz9uGI4rz8tF9tQqkX6hNAx1WyhAjYX3IHR1wK0UBL6XmFY0KhRYAKnwL6c8"
    "zWj3fiYNNnBzz7/qisRyVI5fHtJD0eXgrJkYV+DC2b9y4NmVSWjaK7fqPSHl89seiRL57E7HzxK0PRAg6xE5TUDths/o8OmuBGy4"
    "Ol3MUBiZ6xODh+gMGQjwsx/S9s/mbqeCwBSr6+YQKAiUPlyKzbWK7jrmnn8NKBDLUTl+chzJVh8GZ89EztRqLLgoE+9sHdw5bY+i"
    "U3JCSgEbizp7IFiBvVFSN8WzOjTsiRHjjI89pkgAN0rTMBBgOxDCdrCDAmmj3fPliEkV42VHG61Z5z88u2qiyeH9mtv+VFccliN1"
    "/HLESIV9lFfOnVqFRXMm4uOdCZLTf0qHjr2S46dXdvoaZAUe7xpX/NzKUTjp+EKRumEgwPYgpAsCC+tgtLlWdfe1GlvShzLY3Ovo"
    "w3L0rwHFYenxHhDVTz37lOOnlrOll0zEZ7v6S47/CR38e6K6HD+LZveg/REd2vZI50TpgfbHo/DbW0fiV7MKBSNAUxi5RoBtQ4jZ"
    "xg4RUDvc31CA3d3famvoT05FjtHu+Z6jf9UVhuUIHD+1kpHjzyiqwS0XT8KXcmEfRZP+PdHwPxKNDqL6WUJqD9r2SOemAIHnVyah"
    "rm6KmCdA0n1aIwvvgSkEWIAUq2tDd5+rreg/z7tFue1P9Q1j4T34GR2Qhsi4BTVM1P+cM634510D2fGHKRAQdQJP69D6aLQYLkTT"
    "GemWQmIFRuczCGB76QkJFsDo8H5PgXZ3v6uNtr/MGZlmMfKXKv/5tj8NKAzLT+wBGXy6hY+EcsSvbhgmFZEJqp8j/rAHAs/osP/B"
    "WGy6Oh25JVL7oAIK+blhu2HSOAtgsLpWd/e92gAAFtcieeQvD/1RW1FYfpbup8r+whnleOgWEzoelyrI28nxE2VMeX6WsN2D9j1R"
    "8D8cLe4kIEbgkx0JuPSsPFH/QWkB0hGqEeBniO2ISbsdAZ8NtlSPkR2wqiBADCUYbq0wGG2eD7nvX3UFYfmZtr5hubUwOTyYe342"
    "vr63n5Qbpla+h9nxRx4QiBbnLu4feFKH51eOQoWrTHR/KFcS8/PE9sSkxdsCC+qQYnNeJzzwPDVZAHk0YUqe8xJzPl/3q7pysPxo"
    "D6Tb+TwYklMHX+0U/GntcNHLL66rpUhQA86IRb09INaHwADpRP1DMVh12QSkFboEWKRUEV9DzHbFpMnpgN73DBPLh3cPxNWJ/jOK"
    "Bxrt3tfpQzH9r7ZysCh7QIV9ZMBpZj/9fuVlGWh+RC+iPXL8HPUz8OgEAtTi+XBXoeBbm4bA4y0RbIBy2RA/W2xbTFq7I8DqPqt7"
    "IN63S/6ho/Kqa01c+KcBpWBR9kAx2FTcVVFThj/KUT9F+20PRQuDz8J7cKgOtD8cLfSDikEbH47BkjkTBZAcobAB/IyxnbFrpBgw"
    "n4oB3S90qwHocxZA/ECD1X2vXPzHrX9qKwaLMNQ0yc9g9eKG87Px/QOxIuonw+5/mJ0eA59f1gHSFQKLBBr/sHoEyiqniTkRonXU"
    "wc8Z2xmP2nvQYbJ7iZ1qGZVdXSS54z6tBZAr/7MqJpls3v9x65/qChHxIih/KvTLoRG+1XhySYoU9e+NQisZdIrwWHgPeqgDBBYF"
    "G/CkDt/eF4eLT7eKKYJUIEh6xs8c2xzVWYCCmUhWpSVQrjxMsbqvEVf+cusfGwTVh/pI98LX1hbjwzsHCMNNjt/Pzp+dfi+AX+uD"
    "cm3A4zpsvS4NY/LdnSkBBgFs90xq1wHYPe+PzCxL7ss0gPghKSn2BKPN+xcu/uOHQPUZ/jYvRlpqceP52Wh4KAagm/rIcD9MeV0W"
    "3oPe6QCBSMEGPKXDn9cNQ1H5DNFVwnUBbPtMqu6Bu0N0BFhdp/ZhMaD0Q5Is1dNMts6Jf8orC+9B8HXAJgk5/xG5PowrcOL++WZ5"
    "kl8UO38GPQEHPZQSIDaAdOzLu/vhlOMLRZEpjZM2KzrJzz7vgV2FYsA8z57uwXmQl0L/u1am5s+Eyer2KwaZhfegr3RA5Puza2Ev"
    "rcSr64aJ6Eyi/DniZwAQPB0QIOBRHVr26HH9edlCB2nORKrdzfaP7R/6dg/cHWa7j/TvqxGTKsbLDjq6b3r/bZ43zY5aAgDtfPDs"
    "+PtSByjnT/n+Kmcp/u/ORJGfbX0gGu3k/Fl4D4KsA5ReIkaAUk2brhyH5DyvEAYBbAdNfb4H7nazow4peTVn90EaQO79z6kpF/S/"
    "9CGUVxbeg6DqgFmOtIZk1eH0Ewrwv91xIhpj589Ov6+Bn/9BCQhQSuDRRQaML3BiZK4Po5kJYD9g68M9sLr9NIXXYPXs7R6kB/fa"
    "X6trNeUemP5nZe9L50/5Vsq7XnVWrnTX+yPs/JnxUA/8ULqJwCeBgFfXDkfu1EoMz5EuFOJggG2jqW/2QEkDfD08Z3pGdz8d6CUh"
    "i6TcRKPN8xrRDkz/s5L3lfOnohe6v33B+ZnAXp3Ix4pKf45+eQ9U1gEBAh7X4e+bByF/WgWDALaL6Ns9kLoBkvOcpwUxDSChiqRc"
    "V6HR5m022bwCffBhMwgIqvOXK6xpCMuqORmC8if61f9AFNofZOE90IYOtN4fLWoC/u+OAZhaPh3DsuuYCWDbiL5NA7juPihYDwYA"
    "SLa4LhP0Pw3/4QPuY6QXmc5/lMWHDVekd/b3s/NX3+Gx/AQIeFSHT7cloKK6DEOza7kmQAN2JOzFSoWAdBmf592BQbwhUJn9/4S4"
    "+pfb/9Q/+HCn/W10EYsPW65O66z0Z+fPzlfzIGCvDp/v7I+K6lIJBHBNgOr2JMylQ/l1ksU1XXLXgU0DiOh/VE55msHm+kxcRGBz"
    "dRhtdNc6C+9BYHXAJMvQHB/WXJ4unH8bOX8NGHgW3oOegoBPt/VHSUWZ0ONUh4vtBPsKBG0PrK52U34tkizOBYEvBFSu/s2p9pkc"
    "5Pzd7PxZmYOiyOT4RbV/di2WXzxBov2VyJ+F9yBEdKD1vmjgER0+uiMBk6fNwDAGAQyAbEEFAH4qBEyxeZ7r5rmjAlsAaKlZRCiD"
    "0AY7QFboYOiA2e7CkGwfbpk9SeRT2+6Phv9+9Q06C+/BkepAC4GAvTr8a8sA2EorMCLXy0wA200EZw9c4orgFKv7P4MzysbIjjuw"
    "7YApNvfTMgDw80EyAAi0DqTaXRiUVYsrz8wVhpMi/7b7pYp/Ft6DUNSBZgIBj+rw5oYhyJhcjVEWKm7ldAD7D3eQ9sCDlDxnZSDb"
    "AQWNMMwyw2iwuj+UUgDMALACB9j5O1wYlF2LXx1XgOYH9BKNys5fdQfGEgAQsFsCAU8tTha6nmKlq4Q5gGAbGnAWQKoDyKu5NoB1"
    "APLtf1nV07r9MK4BYAYgoM6fCqUqakrw9a544CGdyKES9c/CexAOOtAig4Btc8dgZK63s96F7QjvgTFQe2B1+QkAGCzOQI4FlvP/"
    "ea45gv7n6J8f2gDT/pQbtZeW4/+2JgJ7dMJYqm2wWXgPAq0DojDwUR2WXpiBIVk+ofsMANieGgMHANpNDh8MNvffAzkPQLxBiqVm"
    "B+f/WVkDabCIBk2xejDG4cSfVw+Trlll58/gI0zBR9t9UaKmhUDu7FOsot6F2wPZphoDtwcdRrsHKVZXU7K1wtE9gO+V86dqQqPN"
    "/RK1GXABICtsoBSWiqGoPWrb3NGS879XD7+o+mfhPQhPHWjdrQcejMK398SJlJdoD2QmgJkQW+BAALEAKXmu2kAUAgoAMDSrxGyw"
    "cQEg03UBLvrLqsU1Z+WIfmkyjH7K+7PwHoS5DhDQJRbg3Y2DRGdAUp500yXbF94DY4AKAVPyqq8LAAMgX/+bVVVssLrbqMWACwBZ"
    "SXvt/O1U9FcLn3cKGnbHoP3+aLTt1oZxjiRpk0XtzxGxIGCvDg/MM2OkhS5W46JABkDugBUCplicuw9h8Y9iyfRBUq7zBJNDFABy"
    "9T8DgF7S/m6MyvMid0olPrxtgFTxT9S/Boxy2Dj13RLVrEgLyb1dQn/WRnLI3z/o78m/V95D/P3dDBgCDgIe0WH++ZmiBZbrATi4"
    "MvYeAAgGwGBzv6zT2WN7CQIkBiDF4pzPEwBZOQNV+EcRz8PzjcL4tdyjh5+if5Yj3gPhuMmhK479Xj06qNL8AR3woE6AK6KaO+UR"
    "WfbI/+2BKEno7z58mL+zR/5z8Xd1ABWz3Rstzkz5uQK88dkd1R603RuN9vui0bg7Bl7PFNEKy0OC2M4ae5sCcHgJAHw0NLMiVXbk"
    "0b3sAHBxBwArZsDy/mLS3x458mfncUQOo5UcMDn8e2Rn3915P6xD0916fHFHP/xzYyJ+v3QY7r3OgPWXjsbNv07HZadNxNmzcnD6"
    "cbk4+RgLjq+14hifDSfOzMMpx1pwxnG5OP+kLMw9ewKWX5SGO6404fEFo/DmmkH4aEt/fLc9Du1Uxf6I/DNJaNjNbgkU0Oeiz8hn"
    "2vM9oH0jgPXO+sFIL6hBstXDQ4LY1qK3nQAGq6sxJafK3j2QP+plsHqe4Q4ARqa9o/5dGJ7rQ2nFNPxvV5yIJtlZ9DzKJ+fafl/U"
    "QVF9464Y/HPDAOydl4Qls8fhjONzMa2iABMLSzA8uxz9JlQibnw19OnViEqrgW4siVOStBrxZ+LPFRH/Tfqz6HE1iEmvRvyEKgyY"
    "WAmzbTocpcWo89hwxekTsfVKM15ZPhSfbe0n0gidoOABHfxyKoHAiqjtYPllEPCIDluvHouh2cQCsK1hEODuJdPqQ4rFU9WbTgAp"
    "b5BUmWiwef5KrQV8CRA/mEeljDY3DFYPzA43XlkxXDgKpv57Ru13UMQtR/gH7o7B22sHYfPlqTj3xGyUlhdiVO4M4eTJYZMTJ6fd"
    "P6MKAydVYEhmBYZmkZRjWFa5AAXdZZgsh/tz+jf0b+k9BmdWIHFiJeLHV3UCCeXnjMsvhddlw41nj8dTN4/EZ7f3E+1uAqQ8SGAg"
    "Spw1g1DVVrgAACAASURBVL1fBnq0X2fNcmAI1QNwayCDANtRpwE6KGWfnFdzem8AgDQBcELlWKPV/SndNMRTAFkpj/qSn+xaLL5g"
    "ojTp7269yCWzHLwHbfdI0WD7bjnSf1iH77fH4qkFo3D5aRNRVl4onLNw9uSEx0uOnhy14sjJ0Q/Jkpx2IEUCE10gQQEHCRmV4vNE"
    "pTkRN6EKY+1lOM5nxYZLR+PddQPRSo5NZgYIBHSCAZaD9qCVWIAHdPhkawIsUyswyuJlJoDtLXpTCEi1e71IAUj/KDmvJt9gdTVT"
    "XoFbABkAHC31P6O6FPvujkXH7ijh6NgBSDn9Tqd4j1y8t0eH+p0xeGHRCFx+2iRYp0wRNLwuzSmibnL4SjRPTj/Qjv6IgUFWRSco"
    "oF8nTJQAAcmI7HK4nA6smTMG/9yQKKbhERgggEMgsPUe6fuzLkh7QHtC57/jutFcEMi2Fke9B1aXn1L2NL33IDb/iJZMG4yyesqN"
    "Ivpn58d7cOTUP70m53nw/OJRwvg33y1FgCzRaJajYYr2qbiO8vlLL0zD5LIi9JOdPtHuipPVgsPvCVMwXE45DJxUCf24akSNqxGp"
    "Cio23HtTEn7YESt0gdIbonhQ3gcWqcgT90XhxGMKORXAPge9AgB2zxO9BgAGa7VP5P/5BkAGAEdJ/V92hkU4OTb0XY6fIj5RC7E7"
    "Gi8tGY5Tj83FyJwZIo9POX3F6RPtrrZT740odQYEBqLSqhE7vgr2kmKsuDANn27p39mOyECgiw2iWoC31w3GuIIacVcG3xrIttd4"
    "FADAYPe+2M2jRx0VABhpcZ4pAQAeAsSI9Eiof7fIYzpKy/H5Hf2B+3RovVvKc0eqEPvhJ6r/Iald7765Kaiudog8OkXJ5CSFwwxx"
    "p39YZkCuUyBAI1Ia45xItU3DVWdMxD/WDRBOTzACd+uFRLSe7NILcLjy4gkYzAWBbHdtR30r4Gu6FHvCUbIAnTUAV8pTANvZAbIy"
    "Hknuf0iOT+QzBfW/K3KNupTvliI7iv4fuiEZ0yoKETO+RrToKZFyMIr3tChDZXYjMaNSpDkoPXDJKZPwr/USEKB2x2alRiAChYBy"
    "+71R2LcrFtMqyzAilwcEse9xH8EeyADA6v5HYvaMpN4BAJtzqTwDgAEAA4AeO3+65cztnoIWKvgjoxahhlwUdj0g5fifnD8KMyoL"
    "EDu+WhT0Ke15ajtktYEAzRkgIJCcOwPXnjEBn9/eT7AklCYRNSMaOEu1WIBH5hlFES3PBuDgy9jzPeigrj2DzfPZyKyacbJDP+JO"
    "AIUBuJ2HALHyHWnxH91w9sKiUVLUG2nRPzn+XZTnp1G7Ovxt9SD8aqZFUN8U8Ue64z9UhhwEBGqQnl+CLZemopGc4AM6sZeRmBYg"
    "0IzdUZhVRwWBfG0wB2DuIwAAYhrgvpFZVZbuAf1RjAF27pTvAfDzATAQ6EnhH+UtzzrBDtyvQ+suySFGitD3bZEd1/7tsZh/Trpw"
    "bjRAZ0hmaFTyqwkEaH/6T5BqIkpnFOK3i4ZL0wXvjZKApAbOuK+keaekR68sH34QuGY7zHtg7Nk44Kbk7ApHrwBAsqX6PgYArHA9"
    "jfypajkt34k31wwRAICcodqGtK9ERP33RInvTY6rsLRIRLRU3EcgQG0HGyoiGJLscsGW0N5dddpEfHtXnMQG7NRHFKhUwOTFp+Zx"
    "QSDbYRwJAEjJc7WOyqmY3CsAYMhz7mEAwADgSKL/K+iynwcjx/lTrl/kbO/XYf+OGFx9+kQkZFSJdj5lQI7aTjUUhfZuUGaFmHpo"
    "nToFz98yXOgV0eORolsCANynw9/WDUIatwUy+2HrIQAQ49ddHSm5NVN7BQBS8pyPmfPrOAXAIKBH0T/1Lr+zbhCwOzIAQMsuov2l"
    "KO21FYMxZfpkUdBGDozp/sDVB1DhJNUIUEqlkajx3VGCIm+LADaAWA/Sr8tOzxVzNfieAAYCxh4AAKPNgyRL9TTJnR/5fQASA2Dz"
    "PMlFgKxwPYn+yThdeUZOJ1UrjHMYC31H/91RwhltnDNaUNdU3S+ifg1E0OEkVDQp2IC0GlRV5ePf6xMlPduhR+vO8NczAtR/WzuY"
    "WQC2xejxHti9oEm+vbkQSGe0e55mAMAA4Jeif7rHPL2wBn9Xov8wBwDkeMjx79sWg9knZgrHNEAe5KO2swx3NoAKBEfbpuHJ+SM7"
    "uwQiAgTcr8Plp+dyLQDbY/SoJsvhQ0qes5IBACtMn+T+r4qQ6L+ZnP/9OhGFlkwvFJS/cn1uT5wYyxHswWH2kEAA3ZVAFw+tvnCs"
    "AJx+QZWHOQDYrcM7awcjvcDJI4LZpoMBACuBJqJ/g9WDsVT5v3qIFP3v0KONjHEYSsuOaOH8X1kyFOmOUhGN/lSFv3SFbhWG5Ugy"
    "JKtS9Sg6FGVotrR/9KrsoUgJTJJSAhedlIkDO/VovycqzHVPKgi86BTuCFDb7hlDQJgB0MAhREL0P4T6/mfZZeevvqEMhhDFLCL/"
    "+3R4aG6KuOqWBvv8lPMfll0lXuPHlSI6tRhR5iL0Ty/DwEl0MQ5LT/dgQMZ0xIyZAp15MmLGTEXihOlibwkIEENAzAt1CRzjseLb"
    "O+KAe3XinMIZALy8dASMVjfNeue5ABqwgcZwBgAGu+dpagM0WF1+UjgW3oNDdYAu/Xl2YZKIjA9sl/Kx4SRELR+Qaf+tl5sE/Zw4"
    "sfKw0/zIMQ3NqoR+zBQMyJiBQt/ZuHLhetx13+N45JmX8MxLf2Y5gj148oVXsPvRZ7Hq9ntx3PlzkTq5DtGjizuBgJISICZgenkB"
    "vrwtXoAAOi+19SZYQkzH8XWTMSSnFia7i20y22Qcbg+MDADYWQfz4SDjM5Rm/rumSEVYGjCOwRAl8t8wZzTixlcJ6vlw1/QSRZ2Y"
    "MV1E/TPPvRbP/f5VtLS0glfg1ieff4mlm3Yibcqx0I+eIvZcAQE0bbGwrAifbuovgYAwBKP0nQiI7rnBiGG5XhjtbOMYALgZALAS"
    "qAMAxI1/V6cKB3lgmx6tO6LDRiid0byd5rHrsGr2GOjHSTf3Ha7Yj6LRfumlMOZ7cfeeZw5yWu0dHWjz++H3t7McxR5Ie+cXe9nR"
    "0SFe//PFVzj5optEeoAYFwUERI+rhm3qFHy8IQG4Jzx10r8zCvV3xaCssgzDc73MAnCgB2YAWAn61PlT5DHS4oWttBzf3B6Pjl1R"
    "aKGIa0f4iIi27tNh48WjJecvcs6HL1Lrl16GjGkn4O333hcOyt/eDn+7H7K/4hWg1S72tb3z99ct3SyBgO5MwLgaOEqK8fnm/sA9"
    "UTiwLSa89HJbjNDLNRePx8DsWnH7Jts/ZkIMnAJgJegrQ0BGZ2BWLa49K1sYo+btYWZkt8eIyH/r5WbETZCcy+GcP+X8ifanyP+t"
    "d/8tnFJbW1tnpMoreECAhNacebeKuoBhh4CAqdMn46vb4wEa1RxG+knfhdiNf6wdhPTCajGDg4q+GATwHhi4BoCVIOjRP439lX/9"
    "hyUjhaMMJwOrRFgPXpcsCv5oAt1P9fgT/Uw5/7sfeabT+fPqm6UAgMamAyg9bjbi0ko6mYARcmFgTbVD0OX+nfqwYqjouxC7cfpx"
    "+WIGB7MAbPcNzACwEvRV7n9org8u11S0UcsVGdYwkQN3SdHVy4uGYUROuaj2P1zBn5L3p2r/Y869VnJIHPX3+WrzSyDg+T+8hsSM"
    "GSJNo5yP1B3gxJnH5qKDiui2yyAgXPR0tw57rqdiQB+MnAZgBsR2SKDGXQCsFMECADT3f/MlacIIkTEKC6NKkf/dUXh/zQCMc5SJ"
    "Pv/Dtfp1F6L/n/3DX4QT6p6b5tV3S0m31J59tagHUFIBEkiTQMCNZ02QZgRQPYAGdK23QkCmfWc0vr09DgVlMzDCwh0BnAJxBwEA"
    "2DxPmxy1MOS5/AYaPsES0XtAA0iSLB5MKKzG++sGCIcZDka1ZZse/h3R2HdnLEqmT0b0z0z4U6h/qvov9J2D1laJ9mcCQJ1FXQK0"
    "djz4lBgWpKQBRI2GPH6ZLmnadZUxrAArPXf0fa4/MxsDM2thtrlUtw8sbs3sgdHOAED1Qwg3MdmkyX8n1xVIlf/b9GHh/Ju36YFd"
    "UTjv+GyRO/455y8iy5xq6EyTcdWi9cL5cPSv3lJSLx98/BlS7B4MmDjjoLHLlMKhq4RH5szAX5cOBu4ODxAgGKt7dXhuQRKSLR7J"
    "6GvARrC4NbEHDAA0cAjhCAAGZ9XizsvHSsNW7oxBK4GAEBb6DpT3X3/RGFE9/lM5/4MBQBWiU4uw9Z69B0WhvNRLATS3tMBSdYoY"
    "uXzovQuUyolNr4Z1SjG+3tIPHdRTf5f6utcbEazV9mjs2xqLomnTMYJmAti0YSdY3KrvAQMADRxC2NH/eR6ML6jBv1YPBHbp0EyR"
    "VCg7fyqmuluHPy8eKhzFwEkSZfxLAIAcTML4aXj02d8L50MDa3ipszq6AYHqUy49qBuguyhFgWcdlyvYnuYQBwAk9PwReL3m9BzR"
    "lstpAPXtpEEjwgBAA4cQfvS/D8f5iuCnqmoNGMDeCEWASgQ1ubQIseOrRdFYT2+pI6qZ5tULAMAFgJpYvrOuRuzYg+sADmUCqL5j"
    "++WmsGCwFPbqqfnJGGXxcApAA3bSoBFhAKCBQwgnoehiUFYttlw6LiyMZzMZz7t1uOxXE3uU9z9UBk6cgd/8jgGAlhZ1AvwcAKB5"
    "DtTaacybhn+sGgjsjBJ6oLYu9iYN0L49Gt/dHodC6gag+wE4DaC6rTRoQBgAaOAQwon+T87zYIzDiTeXD5HofzKcRKOGoIjIaZcO"
    "z84bif4Z0tWyVDHOACC8AUD3SYF1Lhs6tkej5U6JDWoNURFAdpcOF59kFQCd0wDq20uDBoQBgAYOIZzo/+E5XkyrKEUT5f3J8Nwl"
    "Gc5QE/rcbduise/2WOSXFIlRv7/U788MQPgAgO6pgDsvNQsKvemOGNX18miFPjsxcruuSsXgbJ94VtW2Fyxu1feAAYAGDiFchKIK"
    "6jW+9vRsqY3qzhA2mDL1f9OZE46K+ucUQOgDAEoFJGRUYay9DB+vSwC2R+GAzASEmgg2a6cO760ahPT8GlGoy+2A6ttMg8rCAEAD"
    "hxAuQlHFsBwfHr7OKJxn09YYiToNMTlA0dKOKLy9bJBw/KLq/yicP9cAhDYA6OoKqMEFszIFhS5YAA3o6NFIqwxeqqpKMCyH2gGZ"
    "BYh0MfIgIPUPIRyEioqowjhzchU+WjtAREvNd+hDFADoBQA4yZcn8sBHG/0zAAh9AKAAPwKBr9wyVETRBBBDU6+lOoD5Z0/CAJ4K"
    "qLrNNGhAGABo4BDCKfr3uYrRphRNhaCIXOkuHZ64fpSY89+Tfn8GAOELAEQtQHY59Ok1cFfb4b8rGs2hqttbpbTWozcYMJI7AVS3"
    "mQYNCAMADRxCuOT/KapYcHboUqXdDfv0GQViNvzRFP4xAxBeAECqBygX+vDwtckhq9+CAdgehQ/XDMCkyVXSTABuB4xoMXIKQP1D"
    "CBcGYGiODw9ca5IM5O0xaKEUQAiJiJB26XD/VSnC2Pdk3C8DgMgAAAQEY8ZXY9qMQrTcEYPWO/RSiivERHzuO/WoqOQ6ALVtpiG8"
    "AIAPhjyn32ClwhKWSNoDo9WFpDw30guq8c6KwcB2HQ5QAaAGDF5PpVk2jo23x2BK2WQx8S+UAACNuA0X0SIAUFgAfXo1dl+ZImoB"
    "RJGrBnT3SISeS+zQ4fJf5WJQlg9mm1N1+8HiUs92270MAFgBe6dEov8/14Mp08vQsDUWbXdGh1x0JKL/nTrce4UB0QGg/rkIULvr"
    "aAGAwgKUTCsUjjQUWQBi5qgO4K7Lx2AgA4CIt/1GBgCsBL0FQCabE0OyvThvllVE/81b1Td0RyKKESeDXlGRL6K8UAIAi9Ztg+eM"
    "K3DCBTfg+PPnhrQce961ePu998X3am/v0BQAUFgAYocevS5JRNKhxgIoDMAfFw5Hqr0GKXkSg8dBUGTugZEBgPqHEOpCNGJipg9r"
    "L0iXqNHbYtBCICBE5ABFRdt1ePbGEeiX0fvK/74GAM5TL4VuqAUxY6YgylwU0qIzFODZ378a1P3qDQAQ0wHTa1DntKGDOgI0oL9H"
    "IvR52++Mxjcb+yFvajlG5FIhoPo2hMWlyh4wAGDl670SySmAPdcZQhQA6IG7onCyzyL6/o/ktj8tAIDjzp+LuLRSjLQ4MSynOqSF"
    "9uy3f/yr+F7tGgQAnec6qRIvLxgq1btQwasG9Lin0kpyZzScNVPkgUBcBxCpfsDIDID6hxDKQvRhcp4b4/Kr8ebSIcC20DKIivP/"
    "+7KBGCmm/lUe9dQ/tQDAMeddC/3oYgzrhUPTigzImI4XXtE2AFCmA845cZKUBgghfSdpJp3fpsOckyzyvQAMACLWftu5CFD1Qwj1"
    "6J9oRNvUGfh2Yzz8VACoASPXUyG2goz4wrPSoevl1D8GAJEBAChFlJBRiXGOUnyxtp+g1ENO53fqsG52ukjdcSdABNtvOwMA1Q8h"
    "lIWiB6IRPc5itN4RjZbb9SEjFAm1bY3GD5tiYZ9SLCb/BaL1jxmA8AYASi1AVHoN7rjYLLEAlPbSgE73RJq2SKD3kesMInXHNQCR"
    "K0YGAOofQqgDAKIRLz85F7hLMoTkWENBGikS2qbDU3Np7G91QIv/FOEUQPgCACoGdFc74L8jWnVdPhIRDMBdOryxeAjS86tFCo87"
    "ASJTjAwA1D+E0O8AqMWa2ekiqmjcEmIAYLsOF83KhC7NGXD6nwFA+DIAQ+QLgkZkl+O9ZQOAO6PQdJv6Ot0TOXCbXoCWr9b3Q96U"
    "coxkFiBixcgAQP1DCHUGgCaK3X2FRIU2bIlF8+0xmhcqVGzbqsc36+ORWVgi2v/o/ncGAIHfg3AEAAoLQF0ja349RgDJxhDS/Zbb"
    "Y9B0ux4lM8owPMfDhYARKsZAAIAUm+dpo0PMFPanWF1giYw9MMivyVYXnr0xSdDpwghSGkDj0rQlVlT/P35tUtDof2YAwh8AiDRA"
    "lQOt5Fxvi8EBDeh2T4VYgFm+yRiS44XR5lTdnrC4+t6GMwBgxesNAKA7AMYVVOOtJUMlGjREAAABFYrarjhpYtDofwYA4Q0ApDRA"
    "JZJzZ+CDlQPQcUc0DmyJCREAHCOe10tPsmBgto8BQIT6AQMDAPUPIVTFQC2AFg9yiivw3zUJaKe++hAwgBSlUcRWvykWxaWTETch"
    "MBf/MACILADQeU3w+GrcfakxpBgwBQAvOzdDtAJSKk9te8Li6nsbzgCAFe9olYdow2G5HhRPmyYiipYtMRIA0Lg0bY4B7ojGm4sG"
    "iyhuUBAcPzMAkQEAlKFAvz42W2LANseqrt89kYZNEgDYfuloJGYxAIhU8GFgAKD+IYQyAKD8oZdmAFCFsQYMW0+kkYzfNh02zR4N"
    "fXpNwC7+YQAQmQxAvwlVsBZPwXcb4tF2m8yChcgzsPcaaRYAsXlq2xMWV5/vAQMAVrxeAYDB2V6cWpeP9q1y/jMEhKI0KgA879ic"
    "oOb/SXgOQHgDgMEyg0RM0tuLBwtmiRgmzQMAegbu1OGFG0d1OQO2hREHQgzMAKh/CKEMAAZl+3DRCXnAHVE4EAKGj0BK62167NsY"
    "h8KSoqBM/2MAEDkMQPcrgrfNMUl1ACGQBhAg+M4o/OWWYRjjqBHFvAwAIk8MDADUP4RQFSocGpDlw/WnZgN36NC0KRbNBAI0LE2b"
    "YoDbo/HekoHi1j8a5hLIy38YAEQeAJDqAJyYMytTRNVEr2v/OYgVz8E/lw7ChMIqjGIAEJFiYACg/iGEMgCgAqLl52SEluG7IwoP"
    "XZkiov9g9f8rwimA8AcAw+ROgKqKfEH/t2yOkdgwDcuBTTFov02Pz25NEF08IyxurgOIQDEwAFD/EEIZACRk1uK2C9ME9dmwUfsA"
    "gD4jfdZF8u1/xAIwAAguCAp3ACBuB5xYiXRHKb5c0x9+KgTUOgDYHIPWLXr8sCEO9pLpXAgYoWJgAKD+IYQ6ANh26eiQAQCCAdga"
    "hTNnUgFg4K//ZQZA+wCg7pxrEJtWEjAAoBQCDppUiddvGSKoda2nww7ITEXj5hgUlk0T7bx0K6DaNoXF1ad7wACAla7XNQA7L00V"
    "t4s1bIhF86YYzQrRnq2bY7B/QyxKpxUiNogDgBThFID2AIDr9MsRM2YqRlqcGJpdGTAWgFJKuy8zCIDZSGBY489CyyZpJsaU6WUy"
    "AOBhQJHmDwzMAKh/CKHeBribLgK6UwIAZFi0Kk0bY9C2RY//ru6HcfZSQdtyDUDkMQBnXbkIcWkl0KcWI35cqfi5w3LoPoijBwOU"
    "SqKU0tKz0zrBsNr6/ksigMBmPaaXl2BoDgOASBQDAwD1DyHUBwE9dJUxZABAx23R+MeSASLyHxTkDgBmALQJABqaDuB3f34D81Zt"
    "RaH3bPEzo1OLMGDiDAzLqToqIHBoJ0CoAIDmzXpUVU3lC4EiVAwMANQ/hFAVmh5GU8T2Xm0QbYBaN3pEy+L2KDw3dwQSJwWG+mUA"
    "EHoMQPfV2tqG5/7wF5x3zVKYCnyISi1C4oRpGJZ9ZEBAXA2cXoPj3Fa0baEaAPX1vSfSslkPV80UBgCRasPtfB2w6ocQqkKDQ0Za"
    "3Hjy2mRgqwwANsZoVujzUX52xxwT4sQAIAYAkQoA/P52+OX37+joEK8f/ee/WLD6TqRPPQ7RqcVIzJguUgM9HgY0oRqlZYXYvz5W"
    "yq9rQOd/SVo3R2Omi68EjlgbbmcAoPohhKqEJAC4Q4c1544V97gH8w4ARbgIUJsAQFnk+v1+P9o7OiDjAHz59be4ec1dSJ1cJ1ID"
    "lCb6pY4BApP9MqqQM3kqvlndD62b9aEDANwMACLWhtsZAKh+CKGfAkgJCQBQv14CAPNOGw/duODeAcAAQNsMwOEW/TwShRH4+LMv"
    "cP51yzAgYwbi00pkNuDwaQEqJk2cWInR1mn4fFV/+AkAbFBf539JKAXgrinmFECk2nA7AwDVDyFUxWBzYmiuBw9faZQAwLpYHCCj"
    "p1FpIACwVYdLZk0K+iVADABCDwB0BwL+bkDgxT++jsm15yDKXCQc/eFaB4klGDipUujUB0sS0b45Gk3r1df5X5LmTXpUV3MNQMTa"
    "cDsDANUPIdS7AO6/3BQSAKCRAMBtUTi7LocZAI2KFgBAdyCgfIb6hiZcvXgDEtLLkDjh8LUBg+TXN28eDGyORqPGAUAzvW7Uo7xy"
    "KobmeHkOQASKgQGA+ocQ8oOALkkV1Hp9KACALdE41ZfbJ2OASbgG4MgBwIt/1AYAUFZ3NmDvb36P1MI6MUnwUBAgpgFmVuDVeUOF"
    "nmkZADTJAIDqFHgQUOSKgQGA+ocQ8ncBXJAmGACtAwCiZImaPdFjQRQDANWj/UMpdJrLQL/+y1vvaQoA0CIA0Ob3i1//84NPMGXm"
    "eYgeXSzmBhwE+CZV4OUbh8kAIFbTAKBlox771tJdADP4LoAIFQMDAPUPIdRvA1x5zgTgNjkFQFGPRoUAQNtGPY5zWrkLQGsAIIsA"
    "QLlwqO+9/5FwtO3tclm+hhZ1DND69vt9mDX7etEuKGYGKAzGxEq8cN0IKQWg4eehaZ30LHyxoj9yi8sxwuLh2wAjUAwMANQ/hFBP"
    "Acw7PRPYotO2wZNfWzfocUyNjQGAZgFANf7xwceaBQC0lPkBrW1toksgKrWLCaBOgOeuGQlsjtL089C4Lgbtm6Lx/pKBmDi5UrTz"
    "GjRgU1hcfboHDABY6XoFAAZm+3DpiRbNGzwFBPg36jHLlSemtvEcAO2JyKG/+XfNpQAOXQROlLqAi25cJeYFEAigToDfzR2ueQaA"
    "Phs9s28uGIqx+dVIymMAEIm+wBAQBiDP87TR7kOKxelPyXOBJTL2wGh1YnCWF7/y5YtoQomytUx7dmyKxq88Fi4C1KCQA6VRvLff"
    "s1c4ViXnrtVFAEABAb++dqn47EOzq/EnqgHQOACgdB2xdi9cNwrJ8vNs0IBNYXH16R4YbAwAWOl6AQCGZHtRWTEVBzbocWBdjKal"
    "cW0ssCkaZ8hdADwHQFsyPLcaOkMBLpl3a+e4Xq0vaYJgB9ra/Jh1wY2iJuCNBcOBjdFC39TW+Z+ShjXUEqvD/ZeZxDNMzzI738jz"
    "BQYGAOofQqiK0erCsBwP8qdOx741sWiWc4tNGpV6AgBbdPj1Mdk8CEiDQpfv9B8/DZOmn4T6xibhYJUIW8tLSVV8+/1+TDvu1/jr"
    "XKLXY9GwVn2d/ynZLwOALbPTkDCpFiYGABEpBgYA6h9CqAoVDY3IdSO7qAKfLBuAtg16EfU0rdOm7F8TJ4zeNSdmMADQahogW0oD"
    "7NrzTEikAQ4FAe//38f4akMqWtbq0LQ+XnWd/ympXxsHbInCLadPQmKmjwFApNpwG6cAVD+EUBXKGSZZ3Bhjr8GrNw0X9HrD2jjN"
    "G70lZ4yDjosANSl06U78uFJYqk7Fvv0NIcMC0Opol8CK/8O9aFoTLeudNp8HkQ7bqMfsY60YlMUpgIi14TYGAKofQqiDgOE5Huy9"
    "wiCqiuvXxKGJWAANCn02Ks7acl4qYsZXiytcg+3QeBLgke/Z8Jxq6EyTccm81ZJD9ftDDgS0/v5KNK3QoWldP9X1/qeEUnbuqmKu"
    "AYhk+21jAKD6IYSyUO5QTAOcnSby6/tXaxcANBAA2BSNhy9LQf+MruEtDAC0yQToR0/Bxh0PCYcqruzVcFtg15KASkdrA5rvdaBp"
    "FYGAeNV1v7tQ9N+8LgY/3BoPx9TpAsBTPY/atoTF1ed7wACAFa/XAGBApg83nZIFbIoSTla7ACAWHRv1ePXGoWLsrHJ5CwMAbRYE"
    "0mvM6ClYtulu2a1KQ3iU2fz0P02uDokFaP/Pi930TzvPBT2j7Rv0+NeiQcgorMTIXHkGANvCiNsDQ6AYAIPdh2SL0089pSyRswcG"
    "q1PkEE/xOuBXigA1Ko1rYtG2Xo+PlyQiOXc6BkyqDDoLEPOXQgAAIABJREFUwCmA3oEAOh8qCpx57rX4pzwhsDMd0NEFCCTxi6JB"
    "ah+UAIKaIECeFvjCBWharq1UgEiFbYrCC9fSDABn5xwAtW0Ji6vP9yDF5sUoBgCsfEcPAFwYmuNBcVmZiCwOrJEcbZMGhT5Xy9oY"
    "fLOiH/KKpqBfRhWGZjEACIUBQfrUYgzPqcK5Vy/Bi6/8Ff/77ge092BOAIEBVUYKyyCl44ePcOA2I5pu1UksgAaeg/23Ui2MDtsu"
    "HCM6AGgGADvfyPQBKQwA1D+EUJYUuRVwYmElPlg4EP51ejSs1i4AoNeWtbGoq7IjOr066OOAmQEIHAgYOKkcUcZC9E8vg7nAB++Z"
    "V+K8a5bigutXYPZ1y3HxTbdi0frteOip3+KDjz8Tw3mURfUDfV5DIKcC2l5dJLEAa/up/gyQNKyOAzZG4cZTspDAACCy7beNGQDV"
    "DyGUpYs6dApKkQxLPRUCasDQHU7os1G3whWzJvXJLAAGAAHcz6xK0SFAaYHECdNFkaDOWNglhgLxGpdWIv7e9FkXYPGGHfjX/31y"
    "MBDos44CmQVo+goH7hwnFQSujdcEEPav1+MkTz4GZXtFGk9tO8LiUsd+MwBg5eutEhGFSFTinReMATbpsH9VHJqIBdCg1BP9uTEK"
    "t503uk9aARkABH5Ph8i3B9LcfXL0NEK4U3LoTKswcGI5YsdORZSpECMs1Tjjilvw1rv/lhxyR0ffpQUUFuDPi9C4TIemNf1U1f/G"
    "1bFoXhODfbfGobB0mkjfURqPHXBk7kEKAwD1DyEsAECWD1edmAOsj0bDrdoFAPTZsF6P3107QtzdHkznzwBA/bQBAQICA1GmyQI4"
    "XLlwHb77YX/f3TWg1ALs/xQHthjQtCoKTdQpo6L+d6zT42/zhiAtv0pcA8wFgJErKQwA1D+EUBeiEAdne+CsnIJmmn+uAUf/cxFQ"
    "69oYfL40AWn2MnF/ezA7AZgB0IYQEKC2T0oRWKpOwSt//VsfggCJBWh54SI0LpVrAVRlwHR4+DIjR/8asJ3JKgsDAA0cQjgUAg7P"
    "9SC7qFw4VnKwjRoGAPTasiYGtaIQsCaohYAMADRWQ5BbI2oECAwo9w0EvThQbgls/89LaKL6mNUEkuNUTYEtPWMCFwBqwHYmq227"
    "mQFQ/xBCXYhCTJKZgJeuGSnSAPVUB3BrrCalfqVkBK8/KSPo1wIzANCeDBNpgRmIGTMFm3bu6QMmQK43aG/DgXsKpY6A1fGq6H7j"
    "rbHwr9XjFJ+DCwA1YDuT1bbdDADUP4RwqQOglqLN56UBG6RCQDI2WhQCJ1gXjUcvTRazADgF0HPnScV3YkBPViWGZkuviqjt2I90"
    "1DCxAPoxU7D9gSeDzwQodwT8eREalujQuLpfn+t9w62xOLA6Bt8uj4djynROAWjAbiarLAwANHAI4QIABmT5cP4xVnSsi0bDKvUd"
    "/c8ZQkoB/GdxAsbaglsHEC4MADl4ipzpdUDGdNGLT7f29UsvReKEaZ2RNVXghw4IqBQFgnRGv3/1raCeUWca4Iu/oHFNAhpX6dF4"
    "a5wqwPdP1w+H2ebEKC4ARKRLSmAYAPfTBrsXyZYavzRakiXS9oDo/6E5bkwpK8P+lRL933CrtkFA25oYzKqxIiqIdQChDgCGZJLj"
    "r0JixnRRSZ8wfhqM+T5kzjgJRXXnIq/mNIwpmonBmZXQmScjPr1MRNfkXNV28D0R+m7xaaXIKj8ZX3/7veSrgzInQH5Pfwuatuei"
    "cTmxAPF9qvPEyhE7d+fsMUgUVwDXqG43WJyq7kGKzcMAgJUwAIqU58RIiwtpjiq8ddMQtK/Ri1x7IzEBGhQCKdgQhTVnjmUA8DMR"
    "Mr1GpRYLJ3/p/DV44vmX8ennX+FAcwta29rQ0tqKb7//AX/4y1ti6E6+5yzEjJmKhAnThHNV28H3RKgwkLoDLrphpfDRQZsRoNwP"
    "8PzFaFgspwH6UOdF7cvaaMw5PhcDGACw3c9jAMBKEFAWoAaDsj245yIzsF4nnKzajv6njWEs/Gv0+NtNgzEiZwYGBulioFBlACiK"
    "JydOFPl1Szbhv1//72ejY+VPm5tbse3+JzC+9HgBBIKZlgiUKOdOqY0/vf5O8OoB2tvES9s729CwVIfGW+P7VOebVsWK1FzptBLB"
    "1kkTAFkieQ9SmAFQ/xDCRYhSpMji8lm5IteoZQZA1CisikXzrTFwVjigHx+cewFCEQDQ+1Buf2zxMXjxldc7HT99frptT9y0d4hQ"
    "Fb1yCx+tL776Bu7Tr0A0fa4QYAJoTkCUuQizZt/Q+X2DVgfw9dtoWjsYjSuj0UjFsn0U/XesjcabNw7FGHsVRlmoe0d9m8HiVHUP"
    "GACwEga8DqCkrBQNVAfQzdFqNg2wntIAY4KWBgg1AECRf//xZUibehze/fdH4v3J6fc0IibHSX+fFqUJZs2+PmRAgMIGKCODA88C"
    "yKCitQFNt42V6gD6iAXYJ3Rdh+2zR2OAmP/P+X+2/U4GAKwEAUSTeVRZ7MJoezXeuGEoOtZEo35FHBpXxmpSGlbEom21Hu/eNAhJ"
    "QUoDhBIAoAr/QZPKxfu88trbkq9qk2jrI11KX/0P++pRXHcu4tNKBLhQ28H/EgugMxVi7tLNB32HwK0uVuHA/VVopHbAVfF9ouv0"
    "HGJNNC461sL5fw76wAwAK0FQ0wB3nT8GWKfDfg0DAAUEUMHiia7gdAOEEgCgKD06tRhLN+4U79v9Ot2jWX6ZCaC8ugAX8hwBtR39"
    "TwkBFGptdLjOQFNzS3BSAXIaoOXZC9C4iABAv+Dr+ErK/8fgh+VxKCot4/w/234wAGAlCAoAMMgA4Nw6m4g46leo7+R/TgigUGX0"
    "QxcnI25CVcBvBwwVAEAV/5T3t9achv0NjQFzfsp3nj13OaJSi0IiFTBwUjne+LuSBugISiFg65+XoGEhpQD691n0/8frRsBkrUGS"
    "zNaxDeQ9SOEiQFaCgBaVWJ0YluuGbcp0fL2kH5pXxYgIRG1H/3PR0YGVMfh2aTzyJk9BfAaBgMgDAOSYqQhu5W33iPdU8vi9XUoe"
    "/dU33xU/R7AAGnDyP7kP2VViL7fe++hBLEbAOwHeuh0NfcQACJC7Lgprz0pHArf/MfDJYwaAlSBYVaXyK9UCPHtFErAmCvuXx6GR"
    "mACNCn0+rI3C0lPHQRfgNEAoAACi5Sn3Tznwd//1fwGNfJV3aWtrw9Rjfi0odi0PCRqeWw2doQBXLlwfJAAgvZ//nw+KmwEbqVMm"
    "yPpNaa7WW/U4zlUg2nS5AJDtfzJ3AbASBLMOICHTi0WnZgjHqnUA0LA8Fq2rYvDRzYkYbZ0W0NHAoQAAhmYR/V8Gm/N0NLe0Bjz3"
    "rRTTXXnLOjFwh4CG2o7+p4TGGRMTcvJFNwV8H6Q3lAHAR89208G4IOu2Hh/fPACTCiswIpfb/zj14WQAwEoQPABEEcaQHDdqKosF"
    "va62g+8xC7AmGlccN0mwAIG6ITAUAIBEe0/B8bPnSj4qwD5PKSZcv+0BUWWvaQCQXSVuCXSeelknCxLQ/VAAwKe/R+PK/mhcHhNU"
    "ACCxWzo8eLGRi/846MOPGFuuAWAmIBhpAEoBjLFX463rh6D91mjUL4tD4/JYzUr9slj4V+nx9tzBGBXAlsCQAABy1HvO1YuDUvim"
    "1BPsfOhpMR1Qy+2A9Nlix07F9FkXdrZABpQFUIYBff5nNK5KROMyPRqJIQuaXscBq6Nx8bEWnv/Pth4MAFgJ+iwNQBeObDpnnKgD"
    "2LcsHg3L4zQt+5fFA6v1mHNMpmgJHB6AWoDQAABVQQUASh79/seeR5yYB1CpeQAw44SL0CozF8EAAP7P/oiGlQloWBaDhuXBeTbq"
    "l8ehaUUsvlncH46p00RxLhXpsg3kPUhmBoCVoC/uBZjlKhD59XoNOPhfBgBxaFsVg/duHITk3OkYEAAWIFQAAPX/n3bZzZKPCnAO"
    "QKkBePz5l8VtgjQTQG1H/0vpEO+ZV3Z+/oDuhpIC+OQlNKzoL3L0wQIABLop+n/m8mRxUVf3Il0W3oNkTgGwEgTLEJChoYKjjIIK"
    "fDB/IFpXxgg6Um0n3zOjqcc1syYGpBYgpGoAzr9e8lGBbn2Xv/ef3/i7PG1Qu62A0jTAyTjzioXyZw9SEeCHT6NhWaysd8EFADec"
    "nCmKcvn6X7b3yVwDwErQ1yzAjvNHC0O0b2k8GggEaFjql8aheUUsPl2QiPH2UvSfWNmruQChAAAU2rvqV5d0+akAfj6FUfjym29h"
    "cHgwIGOGZlkApQ1w3qqtAZ2HcGgbYNu794o5AA3L+wVHj0XNTZx45krK+PY/Zjychw/UuAiQAUEwAcDALC9O9TpEgR05V7UdfE+E"
    "jCYBlo1nje71eOBQagO0u05HS2vg2wCV96JuAHEvgIZnAdBexKVNxQOPPx+cM1MmAb6+EfU366Q0QLB0+NZo/PbKUQexcuwIeQ+S"
    "GQCwEvRlGmBiYQU+pDTAipiQAAEieloWh/1L41BaWoiYCUd/VXAoAACKxhMzpsNcWIvvftgXnDoA+btfMm+1oNi12ApIA5EGTizH"
    "CEsNPvzks6Dsg8IAtP5hHuoXEABICCqInXdyJlf/s73HT9poZgAYDPRFGmBnCKUBhAFdEo+OlXr89vKRoiVQOIgwBgA0/35EbjXe"
    "/XdgJwEeWgj48NMvIW6cNjsBlBkANadc2vm5A+z+Owssmp84Ew23UAogOAxAo6zDpUz/M+uRxwCAlUDtNIDHAf8KPeqXxKFhaWgI"
    "GVCs0ncNBzoKFiAUAIACAvqPL8Njz/0hKFfhKpH0D/vrMXHaCUiYoL1uAJqHoDNPxvrtD8p7EOD8vwInOvxo2l4kLgNqWNYvOHq7"
    "MhovXjFKXPzD9D/b/2RmAFgJ1EoDUAvS+PxK/PumQWhbEYP9IQICKF1xYFksvlrYH5bOi4LKwxIAiOp3Y2HXZUC9vAr4cEv5/jcs"
    "3wKduUhTaQAlDZI6uQ6ff/lNkMYAy+934Fs0rjOiYXEUGmg+RlCAazTmnpDFl/+w3UfQGYBRee6nk+1eJFlq/IQ4WXgPuutAirgi"
    "2IPbzxkrCpPIQIUaC/DMpaPEXADhLMIQACjTAM+4/Bbxnu2Bdn7d3vP9j/4Dg92LARO10w0gqv+Nhbh26abgnVXnDIDfoWFZfzQs"
    "iUUDpcQCDFqblsXi20X9UFhSJsb/JlvZHrFPch52D5IZAPDD0RcAYGC2BzOrC9GyXC4EDCHZt1gCATedMOGIZwOEVAogvQy5Vafg"
    "QHOL5K+CAAK6WIDbpGLA3GpNVP4nTJiOMUUz8Z//fh20797ZAfDaetTPJ/q/f9Ci/yfmpIjJfxTlsfPjPUhiAMBKoJYhSJbTAKl0"
    "N8B1Q9G+XI/9i+PRQKmAEJD6bq8V0/IRPb66x/UAoQMApCuBqTjvb++9L/mrIHxexbF++/0+ATaklkB17wYQ6Q/zZGy++5GgnpNS"
    "A9D8yMlSB8DS/gHXVXqusCIaFx+TK+h/qsFhAMC2P4kBACuBmoaADBEZpBWnTRARCkXVajv2IzWsbctj8I/rB2GstQz9J/asHiBU"
    "AEBXEVwRNux4KDhDcOSlFBg+//JrUjGgzECoRv2bJuO4X18XvMhfemfp5cD3aNwwWioAJPo/wEC1eVksPpufiJyiGRiWK43/ZQDA"
    "e5DEAICVQE1DQJeQDM5xY/q0qdi/JB6NGnDqRyoiFbAyGk/OSULipEoMyqwUkXP4AAAaCVws3k+4rGD5wm57sWzTLlF7QD9bjcg/"
    "dmwJcipOwRdffRO02oeD8v/vP4GGxdGyTgUWAEipqmjsPG+0SLlR6o2dP9v9pJ9jZ7kGgBWkr9IA9DrC4sKzlyUBK/QhxwI0LI7D"
    "D4skELDilHG/OCWQIlsqdHv6t388yOkFetWdc42Y5d9bACDmAUycgWS7B598/qXkt4KIApQUw6XzV4sCPGIg+ooJoMif0g+mfB/e"
    "+ccHQWl9PNwtgM2/uRj184JD/xMD0LIsBsfWFGIAAwAGP3k9sMsMAFhR+joNcMkxuSJPuW9RPOoXx4WU7JfFvzwGF9Vl/ex8AMqn"
    "x6eV4r7HnpMdTOAodcUvkxMtP/EiMcs/ELl0cTVwajFuu+fRoKYBpO/QIQOMDsyZd6vIwxMACHZNADl/GvgzumgmXnvrveA7f4X+"
    "b96Hxo3jUX+LDvVLAqv79Cz5l+nxxjVDYbZVd97+xwwA70ESAwBWAi0YAjJIlJfMmlyO/8wbgOalscKZhhwIWERsQCyalsRiZqX9"
    "J0FAZ2/9Frm3PqAAQHIq++sbkD71+IAN1iHnGzNmKipPujhgn/WXvocydXDphp0iKqduBNq7QN8YSN+NKv51pkIUes/GPz74OMhF"
    "f4deAHS/mP8faOdf38lMRWHxrzK4+E8Dti4pRIQZAA0cQiS2BG47d4yg0slwqe3Qjzbialoai69v7oey0kJEj/9xe6C4ZnfMFJxw"
    "wQ2dzi5gPkV2Wn96/R2RZgh0lDwwYwZe+evfDvpZwVq0L4oTfurFV8SkQGIDqCtBAIFeAhty/HQWcWklgpG58PqVYiJh8CP/zm8o"
    "/v/AA3XYP58AQP/AAtLFcWhcEovvFvZDcUkphuS4Rc2N2s86izOCAIDNi6TcGn+SxQkW3oOf0oGUPBoN7IGvcjIOLIkV0XR9iMoP"
    "C+PRsiQGn81LQNGUIuipPbAbCCDHNUC+ZOfTz7/qdHaBWEo6ga6tDfTlOspQoHOvWdInAIAWbYvijL/+9ntcuXCdoOrpc9CEPnLg"
    "So3AzwECpaOAnL6yJ3Fjp4rixuK68zoLMol16IvvpeT+2z9/FfVLElC/MBb1BHoDrIdYHo29FxoxNNuNZLY/7IMsPduDZCsDAFaW"
    "PjQYZJxGyUDglSuGo32ZHvsWxoc0CGhbGoOPbkyEbfIUCQR0SweQ44oeXSyq3QOVBujeSz9p+omCMidqO1AAQCkGTLK68E+ZJg9a"
    "dfwhi5gA5fu99++PMGfeaowpPgYxo6cIMNB//DRxcVF3J09CtQu0B4MyKwRgiE2bKoDRoInlmHHCRbjnkd+gWR5wRI4/mMWNhwMA"
    "B544D/tvkqP/AOsgPT+U/z/dY0dilgeGvBq2aQyCwACAlUCThoAMVP9ML645PlsUA5ITVduRBwIEfHDDAOQXFUvpABkEDJGnzKVN"
    "ORYff/aF7IB653wUEHHzmrtE334wWuiUmQBz5q+WP3NfUOU4bHT+1TffYefDT+PMKxYiu/xkjLTUCGaF0ivk5KnOIiq1CPHjSsR+"
    "mwtqUXHyHCxYfSdefePdzvRC91RDnywl+v/ybdQvH4T6hTEBj/7J+bcujcG7cwdjrL1KXL/NDID6Ni4pRIQZAA0cQqQJGahhOW5Y"
    "iqbj8/kJIZ8K6AIBenx6UyJKSiYjqltNADloYgFOuuimXkegbW3SONmXX3tbODvKkwejdU65InikxYm///ND+XP3UdQsL9qnQx02"
    "jSkmVoJaK3c8+JQYWrT2zvtx+z178cATL+CPr/9NpBC6769w/H5/4K/27Wn0/9hZQYv+Bf2/IhrLT5mAhEwvR/8asG9JISQMADRw"
    "CJEolAKgC4LuOnuMyF/+cEs86hfGhbTQd2hdEoP/zktAZVm+6A6gOQGUlya6mkDA3OVbftK5/awv6ejovKHvXx9+gvSS49GPqP8g"
    "tsyJWoDUYpx26QL5M/e5Cz3oux9pGoJqCvo04j/sxT+/l6J+oSOB1fH9C+PQuCgW391MxX9lGJLtFrdvqv1sszhDZg8YAGjgECIV"
    "AAzK8sBVXoSmRbGqO+9AgoDmxTHYd0scTnflCiZgSFY5hmZRVC11BVwy71Y0t3Tlo4nSV3riFRdHv1Io6+55cYpwJ5SdICra+2J6"
    "nrgkaHwZnvv9XzqdqppLtA2KiL5dRPW0dwQO6JV+r7Ar6kCVgz6p+P+mXZVS9L+of1B0Dcui8dBso3D+TP2rb9eSQkwYAGjgECJR"
    "FGNFBYEvXjoKHUv1YcECkJDzb1wUJ9iAucdnIGZCtbhKeHiWzASkFqH02PMFjS9cxc94K8Xx/7CvHresuQuDM8tF5N9Xo3Pp81Ju"
    "Pd9zFuobmw76TLx+PvpvfW1j0Jw/yf5bJB07sSYfAzI9AlSr/VyzOENqDxgAaOAQIrkYkPKWF9ZagKXhkQboDgLqb4kDluqx7Swz"
    "RmSVI25ClagLGJ5ThbixJWJ4D83dv3fvs/j08y/RKvL7knOlKHd/QyP+9MbfRatf9974vr49TyoInIzrl23RBAug6aUU/v3vX2hY"
    "kYz6BdEBp/4l/YqHf4kef71yGEy2GozM7QLVLLwHSQwAWAm0bgjIYFHV8nhHJf593SC0LIrBvpslxxkOQhHaDzdLNO2fLx8KW2Gx"
    "qAugWwSH51RicFYlolOLxVhaarlzuM+A58wrMfPcazHjxIuQXnKcGPJDk+uIhu/LWfk/SgVkUipgGp5VLjYK4ojg0F0dMp3Tgaa7"
    "a7D/Rjn6D4JuCb1aGo3rjs/i4j8N2LKkEBVmADRwCJHOAiRmerH05AxgWZQwbGo77kDL9wvi0b5Ejy9uSsAZzlyREkicWCnYAJoT"
    "QBE99d33G1cqwABd7EOz/RPGTxPOl/rcA9nnf7SpAEo9ZJSdgE+/+FLVokDNLnnkb8uLNwTV+e+/OQ7Ni2Lw6Y0DkF1YjmE53Pqn"
    "th1LClFhAKCBQ4hkoarloTluFEwpw9fz+6NJ5DYJBISXELA5sCgW/iUxuOssMwy508W8gGGdBYIVGCKPrFVAgVrR/k8JARGqX3Cd"
    "dnlnRwLXAyjOX2rPbHvvIdTPjwqyLvUT0f/G09NEJw3n/tW3Y0khKgwANHAIkS5iPHC2B7vOGS1y5mTg1HbYwZB9N/cTQt/x7asH"
    "o67cJtiAhImVP3utsJZEXHBkLsKFN6yU/B5V3SPClxz5+794HfVLh2P//BjUL+wfFB0icNwgg4CyshIMFq1/XPyntg1LClFhAKCB"
    "Q4h0Ue4HcFNLoKA448NavlvQDy2LYkXNw9YzUzHGOk3UBgiqPQSAADEUNHlv0frtkuOL5KJAueK/47v/Q8OacaLqf/8tCUHTne8X"
    "9AOW6PEItf7lcOuf2rYrKcSFAYAGDoFF2gMqCPzNxcnoWKIXhk5tRx1M+WGBzAYs0YsCyPM8ORiYWSEYASktoF0gIObwZ1WKmQbr"
    "7npAOEAxaa8jMiP/jh8+RcPGHJH3378weM6fZN/N8QI4zqouYPqfbScYALAShAWAMFAxYJYHpzgdaFsUIxyk2k66L4SAzoGFsWhf"
    "EoPfXTISrun5iJ1QLVoGh2oYCCj1CTSQaMP2BzuZgIipCVCc/77P0LDZhn03BN/5k660L47BS5eM6orgNPDssjhDdg+YAdDAIbAc"
    "fEvgny4bAf/CGPwwvx/2L4gPe6Hv+f38fvAvikHTzXG471wTppUUCjZAAQJarBFQQAAxAcs33y35xfb2MO8O6Ogs+BO9/uuzsO96"
    "ov0T+0RPSEfO8tiQmMm3/rHddDIAYCUINxZAGgzUsVgvnKLazrmvgQC90nevvzkeu842o3hKEeIzqsQ1w+Rsh8t3C2gJBJDQnQGX"
    "LVjbeVNhX94e2KdDfmTn7//kD6hfYZQi/5v7xvm3LYzF61cMg8lazYN/NGCvksJAmAHQwCGwyMpocWJkrgtjbFV45+ohaFkYGzEs"
    "QHf5vhsQoNe9v06Bb4YdAydVIiq9BokTqwQjoFw0pD4IkAsDzUWoPftqfPnNt5KTlO84CBvKX57y1/rmDuy/eQD23xiN/Tcn9JlO"
    "YLEel8/M5cE/bDPBAICVIKzHA889LksYvEhjAQ4HBCjvS2DotxePxBxfFibYSwUjQCkCKhyUwABN61MXCNCkQpps+P/tXQd0XcXR"
    "lm1Jrxd196b2ipq7rK7XJZkOBoy7sY0LYHA3uNBraKEkoUMooSSAwaYTQggJkAQSQnr7Ce4Vd1vS95/Ze6909Sy5Srr3SbPnzHG3"
    "nma/nfmm7Ky7+iL8/JPfqUoCMZwNIAIj1/txaA8OvD5PivrXJOC7602dgoNdaww4eEMC/rrUjqyRQdEsy7V/7W1VRhcQzgDoYBNY"
    "VIAsrEFKfi08owL41zIbDlyfgN1rDPiuG8vO1UbspvrvjfFovCke36yw4OHJg1BTNQrpeX70yo6IxkHKECR5/E1lAqdGcwKMWRVi"
    "bPCaux7BgYPNrx42yhF0TF3xkz9z/TefYO+Dw7F7WRy+u44cv7FT9x839cL1490c/bO9BBMABkHXzwJ4z8AdE3KAm3oKA6i1E9aD"
    "7FptFLrYf12icAgHrk/ElwuduGvCUIQrRyEj3yeaBqlMYHKFYHdLcwVSlGmDnZUJEFMMA+g5sBilZ8/AJ58rrx7K0bTeiYDK8Tce"
    "/A4H31mO74iEXdNDSvl34p4T+aX9/maFFYXFPiTz3X/N7VNGFxLOAOhgE1iiQCmPBx5VUoXNK03Yd11it88CRDsFKStgwKHrEwQZ"
    "IB19vcSOJ6YNwIzaAuSNKhWlAcoMxGXVIDE3JN4fsNOwIcoS0KuE8jXDplHEctagreyBszWhJ47lfoQU1W0FuycIi7cGPQZUo8fg"
    "IKYtuR0bN2yQnKp4L0dvREAhJ3LPQmM9jvzhWey5zy1F/aR7ivw7mfSJ6P/mnrhvUhas3jN46h/bSzABYBB0m+mAD08dKhwcZwGO"
    "nRWgnx+8XsoMHLkxHttWmfDbq5PwyJSBmDfOi+ryMWLiIDlsIgNxmRExfbBXTljcMqBxxFZ3UJQRiCTYWyEAyu9TZoH+rsUdFJmG"
    "BMo6ZIcRl1kj3jegP0vP96FwdCkuCo3Amgty8MTFdvx3VQYOv70YDbv+1+x0RVag+Rnkzvf75PRVLxs21KP+L2ux79EK7F4Rh93X"
    "UiMmRf2dn4Uigrf3ukSxl2PLKuEUY3+1P5ssNV1GB5wB0MEmsLROAMjglZVVYPsqI/auScTu1QZ8x9KmDnZSsFVSAAAgAElEQVSt"
    "NmDHKqMgBaSvwzIhoN4B+vNvV1jw8ZUpeHLaANw4Phvzz/DiHN9wjC0ZC9eIcvQrrEZ6nk+6XeCVnL5NIQVuKeKnbAFlD3rnV2NI"
    "USWKRpciUDEKU8KFWH6uC/ddMgRrZ/fGXxbbsX2lEQevkzIUuDkR+1bHY9dSeiUvFQfXzkPD5q9av2YnP6nboZG+0tin/O6hvTj8"
    "xY+x9+Ey7L6mp3D+362hiN+kGeZ2rqLaf088MmWIIMM8859tZQYTAAZBdyEMvYsisHrr8Pi0wcCNvYRBZAJwYs6DyNLuVRIh2LnK"
    "gD2rDdi3JhFHbkgQuqS0cuONvbB/TSJ2rDRiy7Um0Vz41SIHfnVlCj68PA3vzkvDujkZeGNOBt6am44P5qfhl1ek4vOrkvCPpTZs"
    "usaMbdeSgySyQY6+p5CGG+OF49+7Rv0ZaO/oVoMZ362Mx+6l5GDN2PdEGId//zQa921rxVcrhEBJzZ8oMVD9XfF/1KuIhfqv1aP+"
    "f5/h4FvLsPfuHJHq3728hxTtU7pf4/0jEkckqrSsAo68WnEetD6TLDVdSgftlAGoWZ8xfBzSC8L16YURsLAO2gMDvYvCsOfVoqK8"
    "TDgRzgKcvlPZJTvjZqdswB5KNa9JFGSAyghHrk8QUn9DPBpUQuSBfp+c/YHrEgWhICdP5EJx9CIDscooEZC2PotwsBZ8tyoRu5eT"
    "043D3tv64MCLE3H480fQuO3vx+kPUDv2KDne3IFDe1D/71/g4PtrsPcHoyW9EBm5pqcU7Wvs+FtE/zf2wuNTBwkSTGeB7Srb1fR2"
    "1kHGsDomAHyw9HuwyPCRAXxy2iDOArR3lLnqaNklRHLiO1sR6c+kv9favz/pz7GG6utmUWsnRywa7q63Yc/9w3Hgldk49JsfoP7f"
    "P0fD7m+BIwdOvDTQcASNB3ahYdNXOPzVSzj4wU3Y/9wF2HPHYOymDMQSOdqnz7zGImUndETU9qyWMjPl5eWCBDMB0N4WpXdBYQKg"
    "g01gOTYBIANYVVGGnSvJSCe26XxYYlkHdKvBgt1EBlYmiBr8riWS7F6VgN03OLHne1nY+3Al9j1zLvb/dAYOrL0CB9YtxIH1i3Dg"
    "jQU48Opc7PvJBOx7skYQiO9uyRD/367lPbBrUZzoP6CrfOLr0ddabdLB9320kOPHDb3wxDSO/tk2RpgAMAi6N0kgEmDLq8OPpw8U"
    "hpEMpNZGmqWDyYC45khO2iz9HkXtK3pg13LJkQtysLgVoT8TtXypg3/3SmoeNTWTi1X6dPqKELmlLMCulQZBeu15nP7X2v6kd2Hh"
    "DIAONoHlxAiAr6JUGElK23IWoBsSAiFmyZELsbQiZunvkNOnv0//VvPPf/LRP5FdG9f+2TYWMgFgEDBJEB3QtrxaPDtjABo5C6C5"
    "o2LpoOiffr7SAF9lqSC9XPtn+5/OGQAGQXcnAUoWIFBZiu9WGoRQmpSMJQvroCtgYMe1RuD6Xnhu+gDZ+Wt/7lgiXVoHXALQwSaw"
    "nJgOyCBSTfTZaQOFoSSDqbXRZmEdtAcGiMyK0tZKI6orKPrnzn+2ixEmAAwCJgitzgW41ojvViZyFoAdcJeK/sW9f079s90v5AwA"
    "g4CdfytZgDAs3jo8MnkIcF0v7LjGiN3XGlhYBzGLgV3XGrBnpQHbVpgwtlSZ+seDf9j+RTgDwCBgIhRdBiADOaakApuXm7CHsgA6"
    "MOIsrINTxcD2a4yCzD4wcSjM3PnPNr+QewAYBOz4j9ELEIbZOw73TcgUhpMMKDtgdsCxiAEir3tXJmLDMjOGF1fBmS/N/OfzzzpI"
    "5wwAg4ANQSudq0URJOXXoqi4Ct8us2AfZwE0d2Qsp6YDKmERib3z4myYPPTiH6f+2eZF+BYAg4DJz7Ew0EfOAtx6YQ6wphd2rDBi"
    "9zUGFtZBzGBg1zUG7Ls2Ef9dbEXemGpBajP43LPtL2QCwCBgQ3Ds+6uFESTn18Az2od/L7Zh/7WJ2EWlABbWQYxgYMcKkyCv15/v"
    "gpmjf7b5hTwHgEHAjv+ksgAm7zisPs8NrIkXBlVro87COjgRDOxcYcSBlYn4+0IHckf6kVxA77Oz/WP7F+lUHfAgID50MXvoyGCm"
    "FNQga2QAf7naIQwqGVZ2wqwDvWNg+woTGtfEY+k5Xq7968CWdFfJGFaH9KKaYBytCy7oFXcqK72oZn3G8HFILwjXa/0NsXTDLIBn"
    "HBacWYCGVfHYvtyEXSuMLKwD3WJgx3ITDq5MxO+uTMaA4SGkcvSvuR3prpLBBED7TWA5DQAXRpAmE4FP5qfi8MoEYWC1NvIsrINj"
    "EYAjq+Jxae0w0cjKnf9sA9OZADAImAicGgbIgFq843BJeCQOCQLAzocJiD4xQBmqI6sS8P6cDKQVsM1jmxfhDACDgA1Be90KWDer"
    "D+pXJXApQAfOjuVoHexcbhQ3Vs7xj4HVW8fRP9s+cAmAQcAkqJ2eC66pGos9KwzYRVkAFtaBjjCwfZkJDSvj8eK0/nDQxD+2e2z3"
    "CpkAMAjYELQLBmiEqs1bh6cmD0IjNQQuM2lu9FlYB4QBivx3LzdixzKTeM2SXrXkB3/Y9qczAWAQaA2CriJkUCmyGlNSic1LzCIT"
    "QIaXnTDrQGsMbFtmAlbF46FL+MEfre0ES6SdbwEU1qzPGDYO6fnh+nRqbGFhHWiEgT6FYZjc43Dn+BxhcLcv5SyA1s6vuwuR0L0r"
    "DPhmkRWFo6uRlCeP/GU7yToo0FYHGUV1SM+TCUAcEwAGZIwbpYyCCJLzauAe5cM/r7ZhH2UBlhmxi4V1oBEGiIRiZS9cd65LGvpT"
    "GNb8nLCwDtKZADAIumwWwDMOi87MQ8O1chaACQDrQAMM7FhqxIEVifjjFU4MGR5ESn6NIKlanxEW1kE6EwAGQVc0BGRg02Qi8Ku5"
    "qTh0bQJ2MAlgAqBR9F9/bTxm1gyTHvzh6F9z+8ASabaVXAJgQHTFA0GG1uKpw4WBUTi4IhE7lxqxi4V10IkY2L7EhCPXJODtmb2R"
    "ki8RU63PBQvrIJ0JAIOgOxiC3gUROPJq8fLUfmi4Jl4YZCYBTAI6EwN7lhkRqRwrrqf25uhfc5vAEmECwCDoHgeBDK7dW4uy0nJs"
    "W2LCd8sMnAlgAtApjp/whmvj8cglQ2D1sPPX2hawRFrVAZcAGBxdvhRAtde7xmej8dp4YZjZCXIWoCMxQOWmPcsM+GahFUVjqsS1"
    "PzH1TwfngYV1kM4EgEHQ3a4F5ozw469X2rFvWSK2LzZi5xIW1kHHYGDbYpMoOV17tkfMpODUv/Z2gCXScU2AqYU169OHjUNafrie"
    "uq9ZWAd6wgAZYKNnHK6oK0D9inhhoNn5MQHqCAxsX2zCgeUJ+HxeMvoXhcS1v3QdnAEW1kFaKzpIL6qjAIkJAB+QrntA0lU/fjg7"
    "DYdXJDAJYALQQQTAiEMrEjApNAImufavNf5ZWAdpbdlGJgAMju5gIMgQW7x1OKu6GPuWGrCDHSBnQTog9X9kRQJend4XTo78NT/z"
    "LJHj6oAJAAOl2xyUjMKweIP98UsGo2FFPLYuMmEn9QOwsA5OEwM7Fhuxm0jAIhPKSstg89K8f47+tT7zLBEmAAwCPggSAYjAmVeL"
    "/NHV+O9VVuxdYhCGmwkA6+B0MUCOv3FFPG4/P0eMoebUP9uctBjQAWcAdLAJLJ3cEOgeh8Vn5IksABluJgBMAE4HA9sXmbB/WSL+"
    "ON+JwcODSOb0P9u0gtjQARMAHWwCSycCviCCVLkc8NGsNBxalsAkgAnAaRIAIw4vS8C08HCO/tmeIZZ0wARAB5vAok1D4JlVxdi7"
    "2ICdi4wsrINTwsC2hSYcWZaAV6f2hTOPr/yxLYvElA6YAOhgE1g6XwcZMgl4dMJgNCyPF4acnSAToZPBwI5FRuySSUBZCTf+sR2L"
    "xJwOmADoYBNYtGsILKCGwAVW7FlsEAadSQDr4GSi/8bl3PjH9isSszpgAqCDTWDRdkLgkjPy0UC9AAvN2ElNgSysg+NgYPtCM/Yv"
    "MeCreUkYMowb/9iGRWJSB0wAdLAJLHpoCEzHoSWJ2Ha1GTupHMDCOjgGBrZfbcbhJYmYGuLGP7ZfkZjVARMAHWwCi/a9AHWVxdhD"
    "qd2FJuxg58/O/xgYIJLYsDQBL03uDwc3/rH9KohdHTAB0MEmsGhPAsyeOjxwYaYoBWzlLAATgDacP5HD3YuM2LjAgtHFlbDn8cQ/"
    "tl+RmNUBEwAdbAKLxoegIIKk/BpkjwjgL/Mc2LvIgG1XmbHjahML66AFBrZcZUb90nhce6ZH9I/wxD+2X2kxrAMmADrYBBbtdUCG"
    "3OQdhxnhYTi0OBFbmQAw+YkiP4SJA4sT8fHMNPQpDCO1gO/9a31uWSJMABgEfBDahQ0XRMQrbj+b3A9HliQwCeDov8n5b5d//G6h"
    "UfSLUN8IP/bDdictxnXAGQAdbAKLPnRABp1qumPGVmDDAgt2LTQ2GX6W7q0DSv03LEnAg+OHin4RTv1rf15ZIkwAGAR8EDpiNgDV"
    "eOuXxGPLAjN2XGVi6cY62LbAhD0LDfjrPAdyRvhFvwhli9j2sA7SYlwHnAHQwSaw6EcHZNhTCiLoWxTGJzNTcWBRIrYyCejWQvtP"
    "fSEzw8Ng9HL0r/UZZYkwAWAQ8EHo0MeCPHU4g2YDXG0UTmC7DhwRizbO/8jiBLwyuZ/oD+HIn+1OWhfSAWcAdLAJLPrTQe/CEMze"
    "Otw/PhMNixM4C9ANCQiRvt1XGbHhCrrzXwF7Xg03/ungbLJE9EYAIuvTh9UhLT9Un1YQBgvrINYxkF4QRnJ+BJnD/fjqMif2XW3A"
    "tivN2LHAxNJNdLD1SjPqFyVg6TgvjJ5aQQq1xiUL6yCtPe1cUS2S80JMAPhg8cGKxgAZfJO3DhP8I3BwYSITgG7m/A8tTMT70zME"
    "FlJlUsh2gnWQ1oV0wARAB5vAol8dZBSEYfPW4KmLB4lokByD1s6JpWN1sH2BCTvlH32lJbB6KfXP0b/WZ5ElzASAQcAHobMJgDOv"
    "Bt5RVfjXPDv2XGXEtivZCXdlErLlSjMaFiXg5nNyYRJ3/tn5s90Nd0kdcAZAB5vAom8dkAMweuowJ1SIw1cnYusVZuwgEsDS5XRA"
    "e3vgKgM+uzQF/YqC4koop/61P4MsYSYADAI+CFpiICmvBq9O6ocjCxOYBHRR2X6lCXsWGHFW1RiYvdz4xzY33KV1wBkAHWwCi/51"
    "QDVgugY2prgCG+dbsGuBUTgLrR0WS/vpYMsVUtf/gxcMFc6f6/7anzuWcIfqgAkAg4wP2UmWApbUeXDk6gRsudyM7VeYWLqADrZe"
    "bsbeBQb8YbZTXP2kK6Cc+mfbkNbFdcAEQAebwBIbOlAcQkp+BOsn98YhJgFdRrZdYcK+qxJxQfVImPjOv+ZnjSXcOTaN5wAw2Piw"
    "nTgGKC1sy6tBydgyqRRwpVE4D60dGMup64AyOfULE/DDC4bAIlL/bBPYJnQPDKQzAdB+E1hisxSwlEsBXSb1/xWl/sVLf5z61/p8"
    "sYRjiwCkFEbWpw2rQ2p+qJ4mZrGwDroyBtLkH1MKwniLSgELErFlvhnbLzexxJgOts03Y/8CAy6qHgmj3PinNb5YWAepnWXLmAAw"
    "2NjgnDwG0gtDsObVoKykFJvnm7GTnIkOHBrLieuA9u3IVQl4+IIhouufejz4LLAOuhMG0pgAaL8JLLGpA4oWDZ46XDPOIxwJZwFi"
    "h4BsnW/GnisN+PNsB7JH+OCUU/9aY4qFdZDaiTpgAsCAY6NzqodH+XlhCO9PSedSQIwRgAMLEnGJfwSn/tkGdlsbmMYZAO03gSW2"
    "SwGWvBpUlJRiyzwzds6nurIJ21l0q4PN88w4siABj40fLPaOI3/tzxFLWBMdMAFg8PHha7dSgFs4FnIwWjs5ltZ1sHWeGXuuMODr"
    "mU4p9Z/HqX+2gd3XBqZxBkD7TWDpSrcC+uDQlQZsmWfBdroZwKIrHYiu/yuNuJC7/jU/NyxhzXXABEAHm8DSRW4FeGtQXFyOjXOt"
    "2CVKAdo7PJZmHWyeZ0H9gkQ8dJ406z+9gK/8aX1uWMJdgADkR9anFdUhNS9Un5ofBgvroDtiIKMgBIO7DldH8nCYsgBzLdhO5QAW"
    "zXWwda4F+y434osZyRhUFEBSXgRpOsAMC+sgVUMdpBUyAeBDyIew/Q5UfljUlV+b0A+Hr2ASoCfZM9+IMytGi1n/RNYY92z7ujsG"
    "0pgAaL8JLF1HB5RWtnlrMGJ0Jb65zCaVAnTg/LqzbJ5rwZErE3H32dns/HVwRljCutEBEwAdbAJL1ywFzAsW4uAVicIBEQlg6Xwd"
    "bJZT/59OS0X/wiCSOfWv+flgCetGB0wAdLAJLF2zFGD31uDFC/vj0OUGbJ5jwba5ZpZO1MFW+cedc82oKSuGmVP/mp8LlrCudMAE"
    "QAebwNL1dJAuEwDviGr8faYDu+cbsYUJQKcSICJdR65IxE1nuGBk56/5mWAJ604HTAB0sAksXbcUYHTXYbJvBPZfbsQWzgJ0qvPf"
    "f7kBH0zKEGQshVP/mp8HlrDudMAEQAebwNJ1dUDOx+KpxY/OG4LDlydi02UWbJtjZulAHWydY8aOOWZsvMyCkuIyWD3ynX8d4IGF"
    "dZCqIx0wAdDBJrB07V4AunM+uMiPL6YlY+88I7YwCehQArT5MgsOz0/EwnCeaMbkK3/anwOWsC51wARAB5vA0rV1QA6I7p6fUT4G"
    "u+aamqJUzgR0jPM/NN+An17UHw5O+2uOfZawrnXABEAHm8DSTfoBPLW47YwcHOFSQIeQny1zzNg914R/zrSjcGSlaMJM18Hes7AO"
    "UnWqAyYAOtgElu5RCqBGtN4FIfxiYjr2zzNg82wLtl1mZmknHWyZbcGBeQZM8w0TzZec+tce9yxhXeuACYAONoGle+iAGtGoIbBy"
    "bKlwVjsuM2ErE4B2cf6bZkt1/0fOHSJ0zJG/9nhnCeteB0wAdLAJLN1sSqCnTjSoHZqfyFmAdor898414otpSRgyzC/eYuCHfrTH"
    "OktY9zpgAqCDTWDpXjog50QNai/RlEAmAafl/JUMyq45JtSWFcPkreHUvw4wzhKOCR0wAdDBJrB0Lx1QetrhrYFnhA9/m+7A7jlG"
    "bJltxjaWk9bBplkWHJ6XiBvqXFz31wG2WcIxpQMmADrYBJbuezXwosqR2DvHiK3s/E/a+W+eZcGBuQa8PaF3s0HTwd6ysA5SY0QH"
    "TAB0sAks3VMH6fkSCbjvrCwRxVI0y1mAE3P+lDHZeZkJ31xqw6jR5eIJZtKn1nvKwjpIjSEdMAHQwSawdE8dULRKz9P2KwziV5NS"
    "sXeOQZAAygawHFsHm+To/zJ/oWiq5Ct/2uOZJRxzOmACoINNYOm+OiDHRdfWfGNLsIUyALPM2DLLjK0sbepg40wLDs1NxJPnDuLI"
    "XwcYZgnHrA6YAOhgE1i6tw6Uq4GLw17h2DbNtDABaMP5b55pwZ7LjPhyShIy5St/fOdfewyzhGNSB0wAdLAJLKwD5Wrgixf0x8G5"
    "iSLK5SxAS+dPmRHKkGyfbUJd6RiYvbWc+uezw/YznwkAg4ANQZe4GugaXo0/T3Vi92yTiHaZBDQTgE2XWnBoTiJW1bj5lT8dYJYl"
    "HPM64AyADjaBhXWgvhp4bvko7J5lxNaZZmyZaRY/dnch53/gMgNeG99XNE4K48W4YdvBGAATAAYBG4Iu9F6AwVOLm+tyRLS78VKL"
    "5s5Xa6FMyK5ZJvxjqh35I6u48U8HOGUJdwkdtFsGILWoDil5ofoUevWMhXXAGDglDNChTM6XItx3LsrA/ssMIvrV2glrKZQF2Tvb"
    "gAlVIwQ5IpLE+GIbwxgIn7YOUpkA8EHig6QvDKQVhGD11mDkqHL833Qrdsw0YTORgG4oG2dYcOgyA+49IwtGT630rDIL64AxgPbQ"
    "ARMABhIbEx1igKLcRE8dZlQPw/7ZRmy+1Kq5M+5s2TTDin2zjfjFhHTRH5Ek1/613hsW1kFKF9EBEwAdbAIL66A1DKTJo4IfPDNT"
    "RMHkELV2yp0lWy61YMdMM/433Ybi0eWweGtEZoTPCp8VxkCYCQCDgA1BV8cARbs06KZPYRAfT0jDvlnGbkMCNs+wYv8sI2b5ikQm"
    "hOv+2uORJdzldMAZAB1sAgvroC0MkOMze2tQNqYMG6bbsONSM7bMsGBrF5aN0604PNuAH541FCZvLUf+fD7YRuYzAWAQsCHo1v0A"
    "c3yFODDLiM3TrZo76Y6STdOt2DvThF9PSEP/wqDIgHDdX3sMsoS7pA44A6CDTWBhHRz3oNKjQd4aPHr2YBycbcCG6VaRCehKsnmG"
    "BdsvNWPDDCvKi0tF5oNT/3w22D6GmQAwCNgQdGcMpMpvBQwsCuDTS1KxZ6ZJpMq1dtrtKRT9U91/vr+A6/46wBxL19cBZwB0sAks"
    "rIMT7weoRVVxKTZOs2LbDDM2T7dgSxeQDdOsODTLgMfOGiwyHZz25zPBdjHMBIBBwIaAMaAmAUEkemox11eI/TON2DTNqrnzPl0h"
    "MrPnUiN+fTHV/QNw5FHGg6/8Me7Z9qV0eAagpr1GAdciJS9YnyIOLgvrgDHQURhIyw/C7I3gh2cOxcFZBhE9a+3ET1Uog0GZjA3T"
    "bCgbQ3X/iCA5fH74/DAGQh2ug9TCCBMABhobm1jCAEXHzrww+hYG8PFF6dh7qVFE0Vo781MRymDsu9SI2dVFSBBz/tn5a40vlu6j"
    "g1QmANpvAgvr4GQxkFYQhMUbwdjRpfhmig3bp5uxaZoFW2JINky14tBMAx4YNxQmT43IbPBZ4LPAGAgxAWAQsCFgDBwbA0o/wPSq"
    "Ydg7g/oBtHfqJyobp1pF5uLDC9PRuyCApKa6PwvrgDGQwhkABgEbAsbAcTMB+UEYvTW4d1yWiKYpqtbauR9PKO2/Y7oZ/5lix2gx"
    "5z8iMhqMd8Y7YyDEJQAGARsCxsAJ1vDy6ZU86XbAe+MzsG+GUUTXWjv5Y8lmiv5nGDG1apjIYHDdn887n/cQ9wAwCNgQMAZOLQtA"
    "UfTIUeX4zyQbdkwzYxORgKkW3cmGKVYcmmHA3bVZMNELf1z3Z8yz3QM3ATII2BAwBk6zH6AGEytGYM90EzZPpUhbf86fMhTvXNBb"
    "pPy57s9nns98SFMd8C0APoR8CLtSP4CnBrfXZuPgDAM2TtFPFmDTFCt2TjPjH5McKBpZASvV/Tn61xwzLN1bB6l8DVD7TWBhHbTL"
    "Yc4PIVlM+Aph3bl9sH+6ERsnW7FlikVT2SzL7qkmjC8fKTIVXPdnzLPdC2muAyYAOtgEFtZBe2GAomqbNwLviEr8+RIndk01iehb"
    "SwJAJOTgdAOuD7tgIOfP+81nnjEAPeiACYAONoGFddCeGKDomkoBdSVjsFWk4M3YpIrEO1M2TLZi/3QDXji7v5jxL4wO7zefecYA"
    "9KADJgA62AQW1kFHDQlaFPAKB0yOWAvnv3uaCb+/OBmZw3yw54WRxnvN550xAL3ogAmADjaBhXXQ7gdbFroe+NgZg3BgmgHfTrJi"
    "82RLp8imyRZsnWIW6f/qMWPFqF+u+zPO2daFuiAByIusTy2sRYo3WJ+SFwIL64AxoD0G0vJCcHrD6FcQwC/Hp2HPVCM2dBIJIMe/"
    "d5oRc6oKkeiuRTp1/OtAJyysA8ZAqEkHqQVMABgQbBS6LAbI8Zo9EYwaVYb/TLRju4jKO9b5E8mgjMN9NZkweSJIy2PnrzUOWFgH"
    "Ka3ogAkAA4ONQzcgAQZ3DSaUDxdX8TZNklL0HeX890014q3zeosbCUneMFJ1oAMW1gFjIMQEgEHAhqA7YoCicCIBN4VycWCqAd9O"
    "tGLzJEu7ysZJVuyYbMJfLnaiYHglrBz9a77vLKyDlGPogDMADBA2Et0AA0oU7vSG8NJZ/bG/nUkAZRU2TzJj+2QzzioZLcgG1/21"
    "33cW1kEKEwAGARsCxgBlAezeMLKKfPjdhSnYPcWEDYIEnL7Q/7N/qhFLfF5u+mOssb3Jiw0dcAZAB5vAwjroLAxQVE5X8qpGl+Db"
    "S2zYNsmKTadJAr6daMOBqUY8UjcUFk9EZBu47s+YZrsW0r0OmADoYBNYWAedhYFkmQQkuGsxrXwYvptsFgRAkIBTkA2X2LB3sgkf"
    "nNcbvfOD4tohO3/GM9u0UPchAMl5kfUphbVI9gbrycCwsA4YA/rGQGpeEInuGtwimgKNwpGfrPPfeIkNOyZZ8LeLnCgaXiGuG1KZ"
    "QevvjYV1wBgInZAOUpgA8GHhw9L9MEDsPykvBIc3jJfOHID9U4yiJHCizp8yBlsmWrBtogVnFo8WZIKu/Wn9fbGwDhgDoRO3A0wA"
    "+MDwgemeGKBUPb0cOLjQh88uSBXlgBPNBNDf2z/ZiKt9eaKcwJG/9vvJwjpI7mQC0EMqAYTXcQmAwccGKPYwQFG70R1B6ahS/N/F"
    "dmy/xIKNl1ix+Rjy7QQbDk424qGaoWLSn7q/gIV1wBgIxYwOUvLbgQAkeYKvMwHQfjNZWAenggGlKXBi2XDsmmQWBIBkUytCzn/v"
    "ZCPePqe3+HfU9MfOn3HHticUazpoFD/mh+Hw+qpPiwA4PMFXUgq4CVAHm8rCOjjlTECipwarA27sn2wSjr41579zohl/Gp8Ez7BK"
    "8dIg1/35zPGZC8UsAUjyhuB0V1ecFgGwu/0vcgZA8w1lYR2cMgaUKN7qjeDx2sHYP8mEby+2YdMEq5CNE6zYQiTgYhv8o8eKSX/s"
    "/PnM8ZkLxaoOGpPzwkjyBuptudUlkjtf3fPUMgBu3zNMADTfUBbWwWk3BdKtgIz8IN49pzf2qEgAEYDdE02YVl6EeGr6445/Pm98"
    "3hDDOmik9L/TGzhoz/aNPi0C4HT7H+MSgOYbysI6OG0MkGOn1L53eCW+Gp+MHZeYRXPg/klG3BBwiTJBKjt/Pmt81tAlCEBecI/D"
    "5Rt+qgRA/AOHJ3CvIAB5wQ+hANkAACAASURBVAYdfGMsrAPGwGmSALrXHxpTLDIAhycb8FTdINi8YfHn3PTH+GIbE4p1HTSm5FMJ"
    "ILTVmh1wq/35SSyJMdg9vlVMADTfUBbWQbuSgF7uWsytLMCH52SgX0FAPCREEwRZz3zWGAOhGNdBsIGuACZ5Q/8yZo4coM7onzwB"
    "cPnnphTU0H8qXS1gYR0wBroMBvoX+GXnr/1nYWEdMAZC7UMACmqIAHwZN6jSeWoE4ALp2oDdHRjPBIAPJh/MrokBZx7f9dd6D1hY"
    "B8ntqQMvEYBaOtu/jIuLiz/FDIBMALzhcLLIAPAmsQ4YA10NA1zz134PWFgHye1LAOrFzb38yJsn6fSPJgBOt688yStPFlImDLGw"
    "DhgDjAHGAGOAMQBdEgDKAHiCL59i9C+W6AGwuMbmJeUFttO1AiYAOthcFtYBY4AxwBhgDOS1pQOpBODw+O5V+/KTXRJrGDo23ekN"
    "/lnuA+CrgHzw+OAxBhgDjAHGQJ6+mwAdrsCCU50B0EwA4uJ6JuWFP+RhQFpvKgvrgDHAGGAMMAZCx9NBoyAA7tDZ6ob+UyYBTk/w"
    "Z0wA+ODxwdMeA8rzvCn5LSW1SYInJGkFUXKC/04S6Wu1+AzcUKg5NlhYB8nNDwE1Uv+e5MZPnQBI0wDdgft4GBCDiw3MSTjpFo65"
    "pbNNV4n699UOVu1Y1f93El3d84bg8ISF2D1h2NxhWN0RWFySmF0RmHJrWogxp6UYoiT6z6P/PYny/9PXIqGvTSI+izcsPtuxdXE0"
    "AUlvQx9H6YLPH58/xgBO/B2A0BZrdsWpTgFUllQ7cLoC85kA8AHsbgdQcV7RTjzaUbXmrMkhCsdMDll2wInZteiVWYueQ+sQN7QO"
    "PYbWoWdmHeKzapGQXSv+3JBdA2NuDcy5zc6W/h+7LPTEJ0XrfYoCGDjCj6GjqpEzpgqekkoUlpdjeEUZRlaWori6pEnG+kpQERzb"
    "QvyRMQiopDpc3OLPywLN/55kTHWp+L+HVZQjr7QCruJKZI2uxuCRPvQb5kdGYUB8/wopsatICX0vCglJzJb0QN9zr6xoXdQiIYt0"
    "UCsRjlz5e/fQ9x1uZV/aJlVq8qA1jlhYB8laDAEaWJakzuSfwpJnAbhCweT8CAOZgRzzGIh26K05DeXvkrMl50NOzJQbgSFHclzk"
    "tEjo5+TQyLGRk6e/Rw6LInRy0Jmjq1FQViGcpy9cjHFnjsSF5w3HlIuKMGtiPq6c7sXy2S5cf3k27rhqKB5YNhiPXjsAz13fF6/e"
    "koG370zFR/cl4TcPOPD7H9nxx0ds+PpxK/76hAX/eMqMfz1txn+fMeJ/zxqx8TkDtvwkEdteSMSOFxOw66X4Jtn9cjz2/rRXCznw"
    "as8Wsv+Vln/+3cvN/16SBPF/k2x63oANzxnxzTNG/OfHJvzzKTP+/qQZf3ncij89ZsWXD9vx24fs+OR+Jz64OwVv3JaOF2/qg6dW"
    "98MPVwzEPYuH4JYrs7Bybi4WzXRj7pQ8TJ9QiEvGF+Gcs0cgXDdaEJARlWVwj63EwBE+sTcSqQjD7JIyEkSWiDj1ypQIRA95Tyij"
    "oWQsBHlQEQdl71vPODBh0Pp8soTa5wqgN7TuNJ1/cwbAklntTfLyVUAGZ2w5dqW2rY4CnV4pKjflRITzVpxHvBJ55kRgEVF3RPzb"
    "ISOrkV9agbG+UoRqR2P8ucOEs1p4qQc3Xp6NB5YOxjPX9cPaWzOEs/v8IYdwgv94yoJvnjFhywsG4TzJwTa+HgesjwPejgPejQPe"
    "k39UyzsqeVslb0XJmypZ34qsO468ESXrTkCiv4b6M0R/vrejRP19qb/f91R6oH/3RhwOv9YDe34aj20vJgqi8e+nzfjrE0QsbPjV"
    "95146840vHRjH0GW7lyYiWvm5GLelDxMu7gQF5w7AsGaMWK/aN+GjKoWuKBsBJVGiKxRloEyMbTvtP+JMoEjXBB5ayYLEn6ORRJZ"
    "WAfJerwC6PLfc5rpfxV7SPNYk7yh3/JVQK03t/tKa85dpN/lPyfDbXWFReRHUWGTcc+maFBKRVMESZE5pctL/CWoGTcKF18wDPOn"
    "5mHN/Bw8uGwQXrihNz64JwVf/MguIu3//tiEzT8xYNfL8Tj0Wg/J8amdd2sOW3GCamdMTvb1OEECGtb2QP1rzdKgyNoTFfo/4tCo"
    "E1E+zwl/ftX33EIHa3sIHQlREw41wYgmFGoiQb9eF4eDr/YQ+7X5eQP++2OjyEz85kEn3rg9DU+s6o87Fg7FklluXDoxH+PPG4Zw"
    "7WgU+0rhGlslsCXKNi7K+NQIYijKE0MlLFH2gbI8lB1S9zZEkwQuPWhvM7qnBBtpCqDDE5gmJfFPvQGwBQlI8oRe45sAWm9uF3fw"
    "R6XkJQNLxtbmkZy7YpApgiMDLQyyKyL+jXtsFUr8pTjjzJGYdnEBls/Oxb1LhuCFG/rgw3uSRQT59yct2Pi8QaTFj5DDeauVCFzt"
    "xN9s6cSFwzshx92Ks1ScG8sxdUB6OppktE0m1CRC6FjJaKjJg5o4qPf7TSnjQGWOb581CtL36YMOrLs9XWQYbroyC5dP9YryRO24"
    "URhTVYrs0VUCs9SjIBHOGkEQCJfU30CYpNJDi0xCG8SVhXWQ3H46aJrU68j1V0nu+7QJQNOrgLeJ+cI8DIgP7SmAs7VoSYmUyMFT"
    "ipbSs0pqlhw9/dqSK71DkT2mSjSznX3WSFw2OV/UzR+5ZoCoL3/2kEMYbjLg5NiFE1AbenV0fpRDP7YjZwce+wTiWBkI2v8WhEFN"
    "FtTZhbfjUL+2B3a+mCB6H7561Iqf35OC56/vi7sXDcHiWW5MuahQkISRVWUYMtInSACVFgwqXFN2ipoiHWqCoCK+9HMuMbCNTT4l"
    "HQQb5WeAv7VnVma1RwmgiUE4vP7zpBIAvwfArP3Yjl6pmyr19xRV7Z2MIXW+N0XwuTXC4HlLKkUnOqVk50zJE5HXk6v6453vpYqa"
    "OhlditIa34iK4KJT7rJjVxv5Np26DpwVi74IQ1tkQRAFpTShziqoSxHvxIms0vYXE0Rz5O9+aBeZBCKqK+fmYOrFBRh3xiiMri7F"
    "gOF+0WdCpQbKGlAGgc4EkV4qMShnqQVhLuDSAtve0HEbAJPyQr+Ii4vr1Q5NgKpGwJyygiRvcBe/CcDsVElrthXJk0HrIV9vI4NG"
    "jj+jICiasgI1YzDxwiIsv8yFR64dgHfvSsXXj9mw8Tkj9r/SUzKuraXj6ffXNdfQ2bFr7zi7m7RJFKJ7GNQkIYogNLweJ25p/PNp"
    "syAIr9+WjnsWDcEV07y44NzhqAyNFVcsqaeFyDH1HUiEuU6UG5pKC0S0o8pl7By7uQ68MgHwBB5sp+hfxSAGDTImeUO/FlkAL78J"
    "0N0cvVK7VO64UxozPktujsqhtGaN+Pt0R5yucV16ST5uuiILz6zph4+/n4S/PWER18cOvtqzOb3amoNvIyXPUbv2DpDl9ElCU7mh"
    "tVLDm3HiCiZd66SrlK/floEHlg0SVyUvOn+4mM8wZJQPdjfdYpFuMyhlBWpypVkJImsQ3UejA1vCEuoEHQTFCOAkT2CC5LpPvwGw"
    "BQlweAJPij4Ab7CeN7TrR/RUpzTmRkT0QUI/p2i+/3C/6Jo+75wRWDDdg+8vHYz1d6bh60etosHu8Gs9W0Q9TU5eqbu35eBlA8qO"
    "hnXQ9QnC0aUGUWZoLXvwXjM5oFspv/uhAy/f3Bu3LsjEzIn5qDtjFIrKy4XDpxsvlDVQ+mgsLjEUpiUx4KuMXXkC4F6Hq3rE6TwC"
    "1HYfgCcwU24EbOo2ZIktHSipQ/V1JSndGEGvLMnRU22eIoqBw/0oC4wVV+VWz8vBs9f1FdepaPAL3W1vXKe6fqVEM1SHpzT9MZy8"
    "1kaYhXUQa9mDVsmBTLCpOXHLC4n48+NWvHlnKu5bMhjzp3px1lkjMKKCiEGoiRhQOYEyBjRQKSmqZ0f0GOjARrGETl4HXnkCYF7o"
    "t3RtXx24t8OSmITNFShO8oYOJueJOhSTAB2DVZl61hzVS79PDUai6YgcvXxlqXdhAKOqynD+ucNFuvHhFQPw0b1J+PePTfju5V7N"
    "V+WionnlShw7ee2dB0s3JAfqsoL6BoNcUmhYFycaEokYrL8jTdxWmDM5T9xU8JZWiMZcKiWIscyU4cupEVk/iRRItoP7C0IxVv8P"
    "Pd3Ozl/1n2UUWJK8oc+SxW0A7gPQarOJuTc/vEJ1eYm9pzWx+KAU1bvCYt666LjPlhqIcsdWicEnNPzmB8sHiatMf3vSIhqTmobc"
    "HOXoW0bz9GuO5rV3CiysAzU5OOrmwuuqWQiqGQh0U4FKdTTs6uWb+uD6+dm4ZPww0WNAtxPMTdkCeqOiRjT2Chsj5hkEhKSIfiBF"
    "om0SS3Kn6yDYmFwQgdPtm9je9f8WWQCHx/dAciHVlQINSXlBsHSuDujApeQHkFoQQGo+HcQAHN4QDLlh9MikWfU1MORGkFIQwLCK"
    "Mpx99nAsm50r5rD/5iEnvn2OavQ9Wk6va9PR83U5drLsZGMZA61dbWxsLWPwltRjQG9MvH93Ch5YNhCzJ+chUjcKrrGVsLhDSMyJ"
    "oEdmDXpl0QAucvhkiyjokOxRcj77gyRtfGJjEpVy84LbrFllHtlht1f9P6oPwO07m5oNxBdlAtAJzj7YwtlTZG/KDQt23lM8fBJB"
    "70K/GG076aIC3LIgU1wtorvzW3+SiIZ1PVrW6ddH3ZNXOXutjRUL64AxoAExUPcYRM03oGzBhucM+PUDTjy2sj+unuHG2WePQEFZ"
    "OeyeZlIQLzIFrZAC9hHocD/pDdRTVj7JG3pP5fjbtQRAS8oADBoz2OkNfiORgACTgHZ2+MrBEc4+T3H2Eus25kREGm5EZSkuvGAY"
    "Vs3Lxk9vzsBfHreI19ua2LwS1a+X7823qNNzIx47GSYajIHjk4IW/QWqEgIFFfTyJE3gfHxlf1w53Y3aM0aKTAGRAIUUUPnA5gmJ"
    "zECqUjooCHDWOK+9SUCggbLyNrf/unbu/m/jOqA3+KrEOAL1nAVoh+heTp/RYRFzxenw5ETE3xtRRc6+CKvnZeNnN2fgT49apXq9"
    "MjDnOCl8NnSsA8YAY+CUMwVi8FZUtkDpLVDdRjjyeg98+6wBv3lQIQUe8XomvcZIvUiUIaASpTFXei6bAhyln4BLB8HTS/9Tz1de"
    "sNHSfvP/j3cd0D9LEADOAJx0dC810LRM5VPd3uQKY9DIaoRqR4nDQzV7erymVWdPkT07e3Zs7NgYA1r3FigNh61kCuj1TJpb8Iv7"
    "knH3osGYclGBeM+D7B/1KSmZTcoatLSPnZA27zISaBDNf97Qb+NyS2zqQL0jlnwdsCzH6Q1s4V6AYzh8VXRPXfl2VXRPKTI6BKOq"
    "SjHxwkLcftUQvH93spgfLoboqDvxObJnI8+OnjEQAxhoyhQo5YPXVTcQ5ACGHuuiLOaLN/bBktm5OOOskcgtrlRlCWqkLIGYUSAR"
    "ArKh2jvaoD7FK6X/nZ7A7R2d/o9TswunJ/AzLgPIzr6VxhditQTonlS7z42g/wgfAjWjsXCmCz+5oY94TUxE9+q6/ZvRDXoS09b6"
    "YLN0YmQVLS1etYtKx7byJG5nytHvMcS1+QwyT3nsfucounwgbJnSaChnCerf6IFvnzOKLMH3Fg4R74SMrioVdpXKoJQhpUZnh1d1"
    "+4mbC9Ei/e8NNlhdgcoOTv9H3wbwT5fLAA3duztf+j11Op/YbNboKsFuqVGPuvLpeo2Yg69E91y375qOu5VhLW07zua/j9aI3rqo"
    "d+2VKXDR79tHv3H/Xhvy/gnKe8cQ9UNN6gmQyudSPqfyMqM8/rnF9xVFEBRdHZtkHE0otN5zllM4J2oSq/QTRGUJdr6UgC8etole"
    "glmT8lARKkZGoR+J4iXR5uZCyqx2b0IQUNL/n9GMHnWA3pFLpBgMmZVZTk9wE00FTPIGG5O8lI7ouiLARgw0PyB+bcoJo+fQWiRk"
    "1cDhDmFYeRkmjC/EnQuH4MN7k8XztcRuW9TuleheZdDYiOh5sEqzoTrKMSkRjXoPlTqo+rlYxWEqzvVYDlR2ng1v9hDYOfhKTzFy"
    "efPzieKBmH8/bcLfn7Tgr0/a8dVjDvzuYQd+8wMnfvlAMn7+/RS8c08q1t+Vjje+lyHk1Tt642e3S/LK7b3x0m198PwtfZvl5r54"
    "7kbVr2/pi5/c0qfp3yiy9k7p/yN56+40vH9fCn5xfzI+eSgJn/3IiS8fdeDPTzjw9yetguj+9xmjuDq27YVEcbecrpI1rO+BRjWJ"
    "iSYwComJJhvqWRWq556jyURrBILfmYgNaTVLoMLGvld64evHLHj+hr64aoYbwZrR6D/cB2O21EdAQZfNLRGCNNlGJ+vAZyR1uBAB"
    "oO89cEtnpf+jHwd6WmQBPIH6rujwFTDRr80U4Q+VwGZ3hzC8vAxTLirEQ8sG4vMfOLDthYTmkblyOr/lFTyOWjR16FHXnKKdxVHO"
    "XO3IlQdZlOhYceKqyJfGru7/WS9sfSFRND59/ZgVn/3QgQ/vT8a676XhxVt748fX9cWPVgzAnVcPwZp52Vg6KxeXT/NgxiX5uPjC"
    "IjG0KTxuNMpDxSj2jcWoqhIUlZchr6QCruIK5BZXicxSimsMnDnFSHGXIcldDntuJSzZlTBmViFhaDXih0jSY5APcQNVMsCPuP4n"
    "IOp/M9CHXoOb/0/D0CqYsyphy6mE01WBZHc5kl0lcGSPxoCiMuQWV4uarmdsBQpKyzGiogxjqseiJDAWvpoxGHfmSFxw/jBMubgA"
    "l03Ow9WXunHNZTm4+cpMfH/JIDy5qj+ev6kPXr0jA+/ek4JfPejEl4/YBbEgUkGE6PDanmiI3p/WiJaSaZNnX6ijUGqiPWamQQeO"
    "sbtKy+FF8t6p9vnQaz3FeyRrb0vHslm5YljRAJkQ9KIMgWyjuzghaKTJi05v6IAp2ze6kwmAVAawuQJ1YgRkl3H6rTj8zBrYXFKE"
    "P3F8Ie5dPBifPuQQM7abQCkP2Gk5G7+NtC5L+zt3dSq5rShdeYb1zahoM9pZvCnVJSkN+a+nzfjiYbuIdl//Xjp+clMfkZa8Z9Fg"
    "rJmfLaKRyRcXombcSJT4x4r5DPml5cgZU4HBI6rRp9AvMEX4IaNExkkRIpLxWREkZEWQSJItiUEllGUiHJLYPTVIHOpD/JAqBC5e"
    "gNt/8BzWvvcJPvzNl/jFb77AR59+gV+SfNYsH0fJrz4n+f1xJfrfkTT9v59KX4uEvvbbH32Op3/6NuZecxcGFp+HuP5lsLnp1Ujp"
    "c1NpjOZXqL8v8b3K3zd9/5IuWurHlBOB0xNERn4AA4b5kDlKIhVEiMZUl6AsOBZ1Z47EtAkFuGq6G2vmZ4l9eWJ1f/z09gyRDfn0"
    "B04xB3/D80YceKUnGlsZi9uUbXinZR+OwJeMq2NlFfg8dxYhaD7fTYRAzrARISRC8MZtaVg+O1dcP+w/zCew1kQIRMmAGrIl+x7z"
    "4qHhPxE4PP63ogPzzljy2wBBi9MT+jw5n96iDjRorpRTFGnOdQAWeeiO1RVCQVkZLrmgEHctHIKP70/CNnXDXtNVvKjUFRuE9j/8"
    "6ohNFbVJ08vkv/dGVDSoROqq9HGD7NT//pQZn/7AgbfuScWLt/bBE6v643tXD8HimS5MvbhADDQZ6xuLwrIyZI+uFM4nNU/CRrzi"
    "vGUHrjjvJoctO2tyfpSSdHhCwokJcimeYA0cLbJROpbQa27mrArklJ+PV978Oerrj0BPq7FR+vF/GzbjsmW3wphZjlTqkznO90Xf"
    "e6s6oYhNdDgHhQ7JeFNTrUXWr5pQtCAR8v4YssgwhtC7wI8hI6vhKanAyEqJNJx51ghRV15xWQ7uWTgET63ph9fuzMAv7k/CHx+1"
    "iVKL6NWJzi4oRCHqaeu2SAL3KnQgIYguG0T1ERxa2xP/eNKM125NF2PQqfm6b5FPJtw0v0ZqKEzSge85dQk0kt91eHxT1UF5Jy4p"
    "3WB3+1bItwFikgAohoYMB6Uur5mTg4++nyzG6Dal9NUOXx1ZssNvN4YfXcelnyPawb/desR28LWeopP4D4/aRH36pVt640fXDMB1"
    "87MwZ7IXZ509QkTo5NQzR1WJyJxShOQ4lGhcHYkbZWdOjpz+HnUgE0Zac1RHOzapfNT0UAph7DTwSS+zWbKr4K66EH/+x3+Eo21o"
    "aNClNMpMYPX3HkbCkDKk0LTQ0zmb8vlURNJtK0TiqD0RndFweIKCiFnUpEEhDJkkSrYhLP7dwOE+uMcSWSiFv2YMJl1YiMWzXLhr"
    "0WD8+Pq+Igv064ecwrnsejlelH1a9Hoo5SHVs9jRPQpq+8EZhHayodGNhVElA7IPf3vCgqfX9MPZZ42AxRVu2vOk2HT+DXQF3+kJ"
    "/TNuQEnfFkF5Jy5BAOjxgSRPcIdcCoipZkBxP98dFAZi4aVubHzOIADT2EpKnx3+aUbxwtEf3aTVlJ5XhohER1rrpUdKKMVH9eCf"
    "3ZGBR67pj+vmZWH6JfkI1Y0S8xQoPTxweLXYVyXdrqTYyeiTA5CicykyFw5dcR5yNNqmIz9NJ366Ynf78e5HnwrneuTIkSZHq7el"
    "JgHnz1qOxCFlSD1NEtAe5CGaOERnHuj3nJRpILLgaiYLSnZBKUuQnaCsAvVhFJaXoSxQjPPPGybm49+9cDCevbEP3r43FV8+YhON"
    "mzQdr+l2hJogKBkEJb3dRvaAA4z2IQRNAQSNMV7fQzyNTA+lJWRFYpMEiPR/LTX/3acOxrVYUjOgO/Bkcn5tTDUDkmGg1CJdp3hm"
    "TV/J8a9nh98e6Xq1QWuqwavr7+oO77eohtdDpF4//aFTNH/9aMVAkYmZcnGhaBwbXlEq0vEZBf4WjT4kZKiNOWFhuMmAO5X7wq1G"
    "6i0j8ySdS2pBGPGDSzHx8tVNDlbvq76+Xvz4yed/oOEkTc5Y17bgKLLQOoaS5ayC1S2VIuh+eqKMQ6UEQeSSiGheSblo5Dz7nBGi"
    "0fOOq4bi2Rv64r37UkRfAmUQWkzOUxNfOXvQWlaMicFpZBhJh0TK3o0Tzbrjzhgp9i3GSIDS/LfPnuMfpTEBkL6wNbu6IskTOtL0"
    "AWPgwNOPxOipBkw146aIlJn3CTr6NurxbUTy+1+RGnV++UASXr61t7g9QfU5eudgrH+sSL32LiIHH0ZCFs0Mr4Mptxam3BpYXDVw"
    "eOlthLCoh6cXhpBOPxaExK8VSSXJp9ReWKSf20tSCyJCOhunlP43ZlbgJ6+928K5xsI6cqQelefPgSmrQnwfnao3gROattnOOBBY"
    "aIm59Cih79XpjcDmqRHYJQwTlg05dcLZEIGgvgRqKvZFxoi+E7oRQs2lb96Vhi8esYuHdkR5QU0O1JmDtcc4fyzHtV31r/YQwciO"
    "nybAHx4jgoiYIQGeQH1KQQ2c7sCL6iBcq9X0xR0e/xtyM6DuswC02cTWaea+mEbFzPqYEb3SfNfwmqqj/s3W6550HfL3D9vx2p3p"
    "eGDZINEpT1e/qK5KUXxaXgAJmUoU39xEZ8mlhjkyomHYXVWIH1SMxCElMA4thYFkSKlIKSdoID0HjkXC4FLZKXdOSjs5LwSHO4CM"
    "YbX4+u//Fk61oUGfqf/opWQqLl/1PfQcWNJp5Il0RlkTS04Veg4Yi/hBpZ2OFcKoQYiEW8Jv/KCx4kcaGkb4oVsh1GOivgnRayg1"
    "H4fRX84eVASLMfmiQtxweRZ+fF0/vHNPCv78hAX7ftarue9ATbJVJQUmBscnQkeoNPBOnGj8pEZf6hVR+sF0LCK4dnpDjWZXdUij"
    "5r/oJX0AqytwLkVoes8AUHqP0sU5Yyrxn2dN0uAVjvxbOPp6dQPe+qOjkENre4ho/oPvp+CZ6/vipisyxb3uytAYcfd7wLBq0WSj"
    "dvJUV6VObnLySnq1ZSMX/ZkfvQaWILdiPKZdfQNuvf8p3P/ES/j+4y9qJvc++hMsu/kBhCZcAVuuD4lDyoWT6QxnZnf50W/UGfjf"
    "xi3Coeq19h+96uslAnDN7T9AXP9iEY13+LnOlwhTT93h5wUsvUnCj93lgyGzHGkF4RZ9CUpPglKWFOUFuQdBuR7pcFPmoEpcNaWb"
    "DAtnuEQW7bU70vHbH9mla8nrj0UMuJQQTQLqiQS8F4frr8gSOtZ9FkDU/kX0/0FcXFwvPWQAmj9A//4mpzf06+R8MRhItzcCaJNp"
    "syn9LJpClEcrultUH12jVzt6ucOe0pAbnjXg4weT8Oz1fXHd/GxcdMEwFPtKkD26CkmeoHQljh44kiN56c66/LrXUdfcmm9dtDDe"
    "eSHhXOnnN9zzGDZu3ga9rUOHD+ODT36LqvFzRTagozMBIgPgCSC9qAZf/eUfMZYBkD7nvGvuEISuozMA5PytudUCWzfc+zg2bN4K"
    "va3Dh4/gg1/9VpRFEgaXtVkWiW5aVE8fpSiViLS6OZGIdr8iHwrKysVLopdP9eKBpYMEMaBM3I6X5NdE1X0G8lRSOvfdufmwgeze"
    "W3H461MWMbdDeZVQax91DBFX/+y5gQk6if6jBwP5JyeJMoA+swBK7Z9G99KgEDoUggV2YWdPafujonolfa804q2PE3XHXz3kFMNu"
    "brkyE5MuKkR5cKzork/PD0iNTrKjp0Y8SlfSHfejr8O17uSPF+mSo1v7zi+bIl29XnHbu28/JsxfhYRBpR2eCSCSQRmHp19eL772"
    "kRjoAWhUObySs2bClFXZoT0ATfgprMG69z7WPX727N2Pi+etFKWCkyWREjloef1RZA3cUtYgmhjQMBy6+lp3xihxy+nhawZg/V2p"
    "+MsTFnE1rsWUyzbKCF2+t2CtZA/PPWeEaOjU7aAgD139E6/+/Tquf7FJL9H/UVkAh8f/iegF0GEWQEn/u4sr8H/PGKVxvWu71nAM"
    "ydmravVvtazTN66Lw/+eMYr78g9fOwALpnvEbO280nKkFwSaupmbavPHcvTtE8KbnAAAFmlJREFUZMCpUezhZ19tcnJ6jHTJfiup"
    "7e/27kP5ubNFg15HZgKo6YzqyudeuixmbgEoJOXdX34msjodfQNAIUlPvPC69PWP6B8/O3d9h9JzZsHUTvhpLWugEANTFDEg4j50"
    "VJWYpjhhfBFuvWooXri5t3hT4qhsgRwcRA876io2E8JmSr0AN12RhYTMGj0PCGpMyqfbTtUX6yz6V5b0gSw5/gv12gtAh4NSaAT+"
    "Q6/0FA6yMeadfY+jnb2cwt//Si8xHOfV29Nx18LBouO4PFgs5so73SHReKRO3VN9/nQj+pM13oah5aiZdJWIkIQgNhzcWz//tTDg"
    "RGA6ErP0/9MgoBdff0/6+kfqddsLoDi4A4cOITjhChg6miAVhEU5pm7KQvF1G2IIP6+98xEsOVS26MjsyNHEgK490ywMo9JjIJfw"
    "+hT4UVhWLq7GLZ+ViydX9xPvWGx4zthcHlSyhl2IFNTLfQBPreon9QHoMQNAtf986gMJfBQX50nUW/Qf1/IDjUhI8gR/IfcC6OpG"
    "AB0CcnY0FU4wvxghAOqD1moa/21p2tWfH7dg7R3puOPqobh4fBFGVpWIO8nK3Xl1VC8MaCc5+jb3I1+65/7o82tbGEc9L8X3Hjx0"
    "GMVnzuiUFLfN5cOA0Wfi48++bHJ0JHQtUBeiSnHTr6n2n9AJQ4AIP1RPf+qldTGEH0lPBw4ewsi6qTBnV4kemM61g0c3INL8Aiob"
    "0CRMGqBF9oLsAWVLaZQuPdpE7yy8//0U/I9IQWuZAlXJsemp3xghAM9d11e/BEDc/Q/Dmus7X6fRf/SNgGpd3gggwBPIh5eXYudL"
    "8aLmpTfmqrwg2HTtjn5fzcDfjhMTxqgLn+4N05hSepCGGvOoS9ic0+zsaUAOpQFFQ15UM57We9F8za0Gn37xdcykuNWfc87y29Cj"
    "E7rcydHR1bZ+I8fhgSdfwp69+8TX10smQPkUv//T33D2jCXiGlyHZ0boOpSHUt0hfPXXf4qvr8fUf2tL2beZS24RGQytpiW2PI/N"
    "xECZjEmlP5qVQkGDUkKgLCHN7IiMG4Wls3PFC5e/fDBJ9BC1uBr8tqrRUL6BoDdbC4UAvBuHB5cNFJkQ3d0EkDv/7Z7gu3rq/D/u"
    "crj9r+otC6DUxag55otHbNIjMRpfATwqun9DdZWHDtObcdjyQqJ4ke4HKwZixsR8lAXGijv11lzpqp3SmCfdZW3Zea/XrlYlsh1c"
    "fDb+9d9vhUGkqDYWlhJpimtufUcjrbBzrrmJa2RDyzGidioW33g/nnjxDbyw9l0xKEgref61d3D3w8/j/MuuQUZRrdzcFuokAukX"
    "cxI2b92uK0J0ogTymlsfkm9JaE8ATpQU0O8TKRCZArl8QLM9qIeI5n3QUKOXb+6N3z9ix356VOnto0sHSvmSAhytswSNZHPficPl"
    "Uz2i0VlnGQA5gA4dcWT7AzqP/qMeCcouH+30hvbq7Y0AAjOx2cdX9xdOtrNvAajB3xTdq1jzgVd7imlgdIhWz8sWh4qemE32StcX"
    "1V34wtlHpfG11u+JGxeave5Hv5Fn4Ku/xFYEp9S6r77uXsT1G9MpBEDRGWUDqOxApZNeg0p0IfRZyPFTRqezollyTvT1SPf/lAlk"
    "zBAA+XNeueouMaxIrwSgVVGTArlfiMZvK7MLlAZiCrLG+ErEbaLvLxkkmo430Fsr6tKBOkug9BLIWdBOcf6vS19/36u9xNhm6g/T"
    "1S0AOfp3eANPyM5Vs5n/p0QCHO7AfeKlQB1lAWiDib1Sswt1xHc0wJSaWONrrdTu34zDxucNePfeVHF399JL8kUqnyZTSS+W1TQ3"
    "6MmP18Sisz+WQ6Ma6EtvvN/CscbKqpl4lehA76zpgM0Ybh55rCfp6LR/a/ghMvT6u9L1P+pF0PtSKAph3X/RfBg1GJXc0ZkC+pEy"
    "rVSCTFSVDuhKcbhuFJbOcuEnN/UVjyaJ64hKloCIgWyTO6O5sF5O/79xZ5oIqMT3ogN9tpz5H9xKD+7FGAGQPqhhUOVghzf032TR"
    "D6CPa4HKBlMn7M9uy5CyADQbut0cfhRwVdfwiHBQ7X7tnem47apMnHnWSHEoaC6Bum5PqXyFYWvVoNcZQk6DoscZi26KmR4A5TN+"
    "+fXfpbnvog6tvS67o9CAIRrTPGvpLTFDIBWSQn0vaRTdyX0MWuuyvUWZWaA0GSa1kiWgQIcib3rV85Fr++OTh5z4jh5JequVsoHS"
    "XNhOhECxz4fX9UTtuFEiKNRV9O+VOv/tLt8qrV/8O71SgCs4T/QC6IQAkNBGExiLysrwzfNGwUBPhQSoI/yG6Pq93KxHL3+9dHNv"
    "rLgsV9y3zxpdKRoRxSGQo3thzFSp/O7iUMjwkQOlCPqXn/9BGMbDdM0N+lxUolCczNSrboi99G0XxQ/9+OvffRUT+FEI5OQF1yFx"
    "sHbPJXe6RGcJ8gPSZEPx+JeUJaA5JPTy5/jzinDXoiF4955U6Yn2N1sjBKeeIaB/I94C+CBOfB0iJfrKqNLQH1FW/ENc/+LkmGn8"
    "i1rKB05wegLv6K0hkEBIDpjY3/afJTZNBTzWaOAWHfpqhy+nrw6+2hO/+5Fd3KGdM9krmvWGjKhqYr2GqNp9ajdy9m0JRdGm7ErR"
    "2PbfbzfJhrJBREr1OpjgJj5LfctpbtT0RkOAumLkFmui9ESMrJ2KbzZsiQn8fO+Hz4rP3N3xk9zKrQOTPOqYCAGVEShDSm8f3Hxl"
    "prj19G1rhOAESwbKS4ANZLc/iMMz1/cTX5PKEzqzw41J3lCjNbPqrBhp/DtOFiC3cqTTG9qtt4ZAQQKyIqgKjcGfHrWKyL3xraPf"
    "tD8qpS87/ENre4o6Fr3zfdV0N8b6xqJPoU+8dkeslhy+zR0+Kp2v9fetN6EoiAzisMhk/PyT3+muoUv5LLu+24NltzwoBvMokafW"
    "umORBgLR7Yjhkcn48Ne/b7FneljKZ9m5ew+W3ny/uNJJ+8b4OUYvgapsQIGaNMUwJOYSUOmUCMHbd6di808MR5UM2rLfjeT4343D"
    "kXU9cc+iwcL5K9ek9Tb0x+kKPCo70VhL/bfREJjrX6O3UoDkfKThQAOGV+OGK7Lwz6fNzZ2qCqhkh3/49R7442M2PHdDH/GUMEX4"
    "/Yukhj26QkL1e3rvW2G03Smd3x6RnDmrUvx8wryVeOrl9fjFr3+Hz778WjOhOu3Hn/0B6z74lXikqCg8qelZYDbe+sMPjZQW+Jm/"
    "SuCHyIC2+PmTwM/692X8hCaJ2xKMnxPfV2WGiRhv7A20IAR2VwjeknKce+5wkcp/794UcWW66Y0D2XY3yvabuv3X3ZmGujNGCpvv"
    "8EiEQ2vsNkuggfrlnN7Qv4xDSwd2EQIglQJScktsTnfw02QamqKjUgAJgYuYYHxmRLwKdd65wwXDpPGQz17XFw8tH4QrpntQESrG"
    "gOFyh36WlNKnf6d+oIMd/ukZcYqsxdvqsqPtPbxOU6FGLbqp0GtQqSAo9BnZ+esXP9RUR9MBqbmUfq/PCA3xM6xWDIkyZ8n4oal/"
    "jJ/T22NV2YB+rSYENM2QrkxfcN4wYb+fjLLfdMPK5grJNX9d2uoGmvdvc/mnxHjqv/UsgDWnssyeF9rjlK43NNLVNr1IstyYQmkm"
    "0ZQiv8MthB7IoXftqYbvlmr4EoAkEGr92buUyHfdhTH3UorOr6mQQ6HSlWK4NdcPyzF1kKQz/NhV+JGvdbG0ow7ULyTSr025kTbs"
    "dw0MOdK8DrLzutsHT6A+qaCWXrZ8Klab/k6QBPiWOqnG4Q006NOABJuce2tCf671Z+wuInpG9CA60AUL44cxcBwMyNelj2m/dXmW"
    "Ag1J+aIk8bV54Ig+XSX1H70URtPL7g68RmyHWI/2ymdhHTAGGAOMAcZAUAsdNDq9Icp8HrLl+Gq6WOq/jVsBmZVZ9rzg/zmp4cGj"
    "z0wAC+uAMcAYYAwwBpwdnvqvgc3tu1l2kl3V+Ue9GJhbeb7TG1Kcv676AVhYB4wBxgBjgDHg7ATn7/AE3o7rX2zqorX/tjMBNpfv"
    "BlKA08ulADY2bGwYA4wBxkB3wUBAdPzbvaH/GDIrs9R+sTssheXE2z3+lwUJ4H4AHYCShXXAGGAMMAacHauDRmpYdHjDB8w5FV29"
    "7t/WktiOqX9xP7sn+HWSdDOAmwL58LEBZgwwBhgDXRkD9eTvbLmVi7qp81eW9I0bM8tLHN7QDumeLDcF6gCgLKwDxgBjgDHg7aj7"
    "/l1m1G87NgXmhQ41pUj48PHhYwwwBhgDjIEug4GAFPm7/W/GpXms3ajp78RIgM1VdbWTxsF6g3Q7gEmA5oBlYR0wBhgDjAFne0T+"
    "+RGaDPmlaUBJX9nxdffov8WSJgW6/HeIIUHcD8CGhw0PY4AxwBiIeQwE6qWO/+A3CUPH5sn+rrvW/Y8/KdDh8j+VzNcDdQBcFtYB"
    "Y4AxwBhwnrrzb0gSL/yFd1hdVZXdvOnvuEtKifQZYba7Ay8l5fO4YDY+bHwYA4wBxkAsYiDQQNNuHXnhPbZc3xmSi2Pnf2IkIGu0"
    "3e4JviEeDuIZAToAMwvrgDHAGGAMOE/M+TfSy6aOvNBBS07Vhez8TyETYO9fnGz3BN9lEsCHjg0vY4AxwBiIDQwExAM/Dm/4sM3l"
    "n8LO/zRIgGXImAy7J/ALJ/cE6ADYLKwDxgBjgDHgbNv5NyjO3+qqnin7Mq75nw4JsOZUpto8gbd4WiAfPDa+jAHGAGNAvw1/ITi8"
    "oQPm3Mqp7PzbsydgaMBh9wRe4ceDtAY5C+uAMcAYYAw4o50/zbDJC++x51SMl1wXN/y105JfSUrzWB2ewPOqOQE8LIgPIhtjxgBj"
    "gDGgZeRfT0N+6KqfLbeCu/07aEkkYFCl0eby/0AqB/DEQD74bPwZA4wBxoC2E/4cnuAGS6a/SnJVHPl3IAmAGBhkzfGtcuaF6apF"
    "Iz8gxAaQDSBjgDHAGOhEDDQqs/3t7uCfLEOL89n5d87qoZQEbLnV02jIgvSKoL/e6Q1QOoaFdcAYYAwwBhgDHYWBRvI31I/m8ATe"
    "oSft2flrRALMuVVhhzewUarBCBJAzIwPP+uAMcAYYAwwBtoZA/4GZ16wgfyN1VX9eFxKia1FnxqvziQB8iuCuSW5dnfgo6SCCJwe"
    "f4PT42cSwAefjT9jgDHAGGgfDHhI/PXSNb/gfltu5WK5L60pGOWlyZIbLlJKbLYc3w9p9rJoDnQTEVA2joV1wBhgDDAGGAOnhIFG"
    "p9svNfu5/d9Q1lnyPcLxK4/Y8dJuNW+ENadqrsMT/C4pT2QD6sXm8cHng88YYAwwBhgDJ40BPwWSDUl5NbC7/O8Z+hdnqQJPdv46"
    "Wk2pGGNmeYnD7f9c9AV4AlQS4GwAGz82fowBxgBj4MSjfk9Tyv+QLdd3C71SK7kavuan+74Amhxoy636vtMbPJLkDSlMjrMBbADY"
    "CTAGGAOMARw36qeUv8v/d3tOZUT2LxRgcr0/BlbTRlld1efa3f5vm7IB3BvAxo+NH2OAMcAY8LQZ9Tc6vWHYcv3PmgdV9pZcCqf8"
    "Y7ck4B47yOby/djpDTWKmQHcG8CHnx0AY4AxwBjwRNf6I7C7A9/YsqumNNf4ucs/VleLKxrWrMrzHe7AX6UGQdEbQE2CfAhYB4wB"
    "xgBjoFtiwC+ywtIwuWA93e03ZpYPkDwG+Q52/l1gNW+keFo4t/p+auyQbwpwk6Dmh5CFdcAYYAx0+tW+hiRvsJHKw3aX/ytTZvWZ"
    "UYEjd/l3odViU61ZZZU2l/89h5eecAzR/c4Gh4ckQOMdWVgHjAHGAGOgS2LAX++gDHA+3esP7LC6qlY7BpYlSW6Co/4uvlQbnJVl"
    "sLmqJ9vd/j87KRvgDTU63BI4tAcpC+uAMcAYYAy0r+OnUb4R2D3Bw9QXljiowi07Bo76u9mi64KCCNj7FydbXb7VdndgkzOvhu59"
    "NsrZACYCbIDYCTEGGAOx7/gbaUqswxuCzeX/0JJVEVT5Ar7e101XC9ZnGDh6iDXHd7vdHdhGLFEQAVEaYCKg/SFmYR0wBhgDp+r4"
    "w7C6fb+y5vouiMuKGCTzv5qb/Hi1YIASEciszLLmVt9v9wR2S0QgJGcEuEeADRA7IcYAY0DHGJDKuPQqrCjrhmFz+z615FZPiBtU"
    "aWwO/EQGmBcv9WrJCK1ZPo/V5b/D7gn8TyICYWKVRAbqdQB0FtYBY4AxwBiQMNAUoAlb7QnW212+jyw5lRPjMgosrWV8efE6HhEQ"
    "QDH2LR9gy61ebHf7vxavDQoyEJBuDri5PMBGmI0wY4AxoGVjH9X25ea+/Xa3/6dmGt+blWWIGhHPjp/XqROBuEGVTnNu9XSb2/8e"
    "AU1qGJSzAtLtgUY2hGwIGQOMAcZAB2KAbC0FX16K9sOixm93Bb6x5vjuM+VUjFLN62fHz6s9VnSzyIgEU7ZvtM3lv83uCfzV0ZQV"
    "CKlLBEwG2BGwI2AMMAbaz+nXy06/Kdq3uf1v23L90039i/u1+igcL17tuHqqgCWyAra+o1JsOdWT7G7/y3ZPYIOzVTIgalNMCNgZ"
    "sDNgDDAGTrSZT7KdLZy+wxOot7v9X1jc1beasstHx8XFxTebZwrS2PHz6pRFQGs5J9qRUz5EIQMOcZVQgFa6hiIBuoEHDbEBZCfI"
    "GGAMtNq9L9tHf6PDG4x2+r+3uvx3WjIrquNyS2yyye3Rli3mxauzVqus0za0ItuSW3WJ3e170uHx/5FArACarqbIDSzUucoZAnYI"
    "7BAYA90NA1Lf1NEOX6rpuwO77K7Ah7bcqpuF00+Jdvoc7fPS3WoCZctu00GFTmt2dYUt13e9wxN4x+YO/JsOQBMhEBmCoFIykFhw"
    "c1OhIlofWBbWAWOAMXByTr5F5lPVGyUcPtm+CKiHyu4J7Ld7Al9YXb4fW3J8Ey2Z1V7qtToh+8qLlw5Xm2A19Rvd3zK03GfLrl4k"
    "lwv+ZHf790uEQCEFJCFxUORsgTKMSCIH0oFS7r4qPQbRwgabdcAYYAycfrTeqij2Rx20yBG9kKDs6NU2TQQ7jXa3f4PdHfzIluv7"
    "Eb3HIrr3k0Y4okylfG+f7+7ziu11bCD3HZViyq0caXP5x9lyqxfZXf6n7Z7Ax3Z34N9EDKQ7rtHkQDpMQrwyUVCEDR7rgDHAGGhv"
    "DKhtjHDsobZtkhTVN9jd/q0OT/BLm9v/pi23+gGrq3qWJdNfZcgszoobER3hK7ayqabPkT6vLrlkkB+rY3VEgnFo6UAiBnaXL2jL"
    "9U215Pqvs+f6nrS7A6/bPcH3bR7/Zw63/892d+B/Nk9gl90d2G93+Q/b3Qr7DsFBWQQW1gFjgDFwqhggh+8OwO7yUzPeQbvbv5cc"
    "u93t/5fdE/jS7g780uEJvGVz+1+25fjus+T4FlhdvnOsOYEya1aZJ67pqd3j2kJ2+Ly65erRXDI4CeZLIy7Tx2QYsqozzdmlhaah"
    "lSNNWZXF1pzKMktuZZXFXeUn8sDCOmAMMAZOFQOWXF+11MNUXULzT8yZ5cPJsRszywfEOfKTWl7FO56dY2fPi9dJkAKl8aUFOWCm"
    "zIsXLx2XOo+yWbx48WrHpRABFVFQi3IAWVgHjAHGQHtgINrGtLBBvHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9evHjx4sWLFy9e"
    "vHjx4sWLFy9evOI6af0/MaNaBeQS1BMAAAAASUVORK5CYII="
)

PWA_MANIFEST_JSON = """{
  "name": "Rescue Now \u2014 Vehicle Recovery & Transport",
  "short_name": "Rescue Now",
  "description": "Request vehicle recovery or a planned vehicle movement, matched to a checked and approved local operator.",
  "start_url": "/app",
  "scope": "/",
  "display": "standalone",
  "background_color": "#0f2a44",
  "theme_color": "#0f2a44",
  "icons": [
    {"src": "/icon-192.webp", "type": "image/webp", "sizes": "192x192", "purpose": "any"},
    {"src": "/icon-512.webp", "type": "image/webp", "sizes": "512x512", "purpose": "any"},
    {"src": "/icon-512.webp", "type": "image/webp", "sizes": "512x512", "purpose": "maskable"}
  ]
}"""

SERVICE_WORKER_JS = """
const RN_CACHE = "rn-static-v1";
const RN_PRECACHE = ["/manifest.json", "/icon-192.webp", "/icon-512.webp", "/favicon.svg"];
self.addEventListener("install", (event) => {
  event.waitUntil(caches.open(RN_CACHE).then((c) => c.addAll(RN_PRECACHE)).then(() => self.skipWaiting()));
});
self.addEventListener("activate", (event) => { event.waitUntil(self.clients.claim()); });
self.addEventListener("fetch", (event) => {
  const url = new URL(event.request.url);
  if (RN_PRECACHE.includes(url.pathname)) {
    event.respondWith(caches.match(event.request).then((hit) => hit || fetch(event.request)));
  }
});
"""

ICON_LINKS = ('<link rel="icon" type="image/svg+xml" href="/favicon.svg">'
              '<link rel="icon" type="image/png" sizes="32x32" href="/favicon.ico">'
              '<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png">'
              '<meta name="theme-color" content="#0f2a44">'
              '<link rel="manifest" href="/manifest.json">'
              "<script>if('serviceWorker' in navigator){window.addEventListener('load',function(){navigator.serviceWorker.register('/sw.js').catch(function(){})})}</script>")

# Raster icons (generated from the same motif; embedded so no static files).
APPLE_TOUCH_ICON_PNG_B64 = (
    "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"
)
FAVICON_PNG_B64 = (
    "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"
)


RESCUE_REQUEST_PAGE_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — vehicle rescue &amp; transport across the UK</title>
__RN_ICON_LINKS__
<style>
:root{--ink:#14202e;--accent:#e8590c;--line:#d8dee6;--mut:#5a6a7a}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--ink);background:#f4f6f9}
header{background:var(--ink);color:#fff;padding:26px 16px 20px}
.wrap{max-width:680px;margin:0 auto;padding:0 4px}
.brand{font-weight:800;letter-spacing:.06em;font-size:15px}
h1{font-size:28px;line-height:1.15;margin:10px 0 8px}
.sub{color:#c7d2df;margin:0 0 16px;font-size:15px;line-height:1.45}
.deal{display:grid;grid-template-columns:1fr 1fr;gap:8px}
.deal div{background:#1e2e42;border-radius:10px;padding:10px 12px}
.deal b{display:block;font-size:20px;color:#ffb37a}
.deal span{font-size:12.5px;color:#c7d2df;line-height:1.35}
.assure{background:#fff4ec;border:1px solid #f3c9a8;border-radius:10px;padding:12px 14px;font-size:14px;line-height:1.5;margin-top:12px;color:#5c3a1e}
main{padding:18px 16px 40px}
form{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px 16px}
h2{font-size:17px;margin:18px 0 8px}h2:first-child{margin-top:0}
label{display:block;font-size:13.5px;font-weight:600;margin:12px 0 4px}
input,select,textarea{width:100%;padding:11px;border:1px solid var(--line);border-radius:9px;font-size:16px;background:#fff}
.row{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.seg{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:4px}
.seg button{padding:12px;border:1px solid var(--line);border-radius:9px;background:#fff;font-size:15px;font-weight:600;cursor:pointer}
.seg button.on{background:var(--accent);border-color:var(--accent);color:#fff}
.tri{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:4px}
.tri button{padding:10px;border:1px solid var(--line);border-radius:9px;background:#fff;font-size:14px;cursor:pointer}
.tri button.on{background:var(--ink);color:#fff;border-color:var(--ink)}
.q{background:#f0f6ff;border:1px solid #c9dcf5;border-radius:10px;padding:12px 14px;font-size:15px;margin-top:14px;display:none}
.q b{font-size:20px}
button.go{width:100%;padding:15px;margin-top:16px;border:0;border-radius:10px;background:var(--accent);color:#fff;font-size:17px;font-weight:700;cursor:pointer}
.err{color:#b3261e;font-size:14px;margin-top:10px;display:none}
.ok{display:none;background:#eaf7ee;border:1px solid #b7e2c2;border-radius:12px;padding:16px;font-size:15px;line-height:1.55}
.small{font-size:12.5px;color:var(--mut);line-height:1.5;margin-top:12px}
.hp{position:absolute;left:-9999px;top:-9999px}
</style></head><body>
<header><div class="wrap">
  <div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE NOW</span></div>
  <h1>Broken down? We&rsquo;ll come and get you.</h1>
  <p class="sub">Emergency vehicle rescue and planned vehicle movements across the UK — England, Scotland, Wales and Northern Ireland. Requests are accepted UK-wide and matched where a local operator whose documents we have checked and approved is available; we never promise a truck where none is approved. Fixed, transparent prices — no membership, no call-centre runaround.</p>
  <div class="deal">
    <div><b>£90</b><span>emergency minimum, first 5 miles in £75 base</span></div>
    <div><b>£65</b><span>planned movement minimum, booked ahead</span></div>
    <div><b>£91.80</b><span>example: 12-mile emergency car recovery</span></div>
    <div><b>Fixed</b><span>price agreed before we dispatch — no surprises</span></div>
  </div>
  <div class="assure"><b>Honest description, honest price.</b> Your price is based on the vehicle condition you describe below. If the vehicle differs materially on arrival we may re-quote; if the job cannot proceed because of misdescription, incorrect location or no-show, the attendance fee applies (£90 emergency / £65 planned). A card pre-authorisation for that amount is taken when dispatch confirms your booking — it counts toward your job price.</div>
  <div class="assure" style="background:#eef2f7;border-color:#c4d0de;color:#33475e"><b>How Rescue Now works:</b> we are a booking and dispatch platform. Your recovery contract is with the independent operator who attends, and that operator is responsible for the recovery work and any damage arising from it. Rescue Now is not liable for damage, delays, disputes or either side's taxes; we help by keeping the booking record, price agreement and arrival photos, and passing messages between you.</div>
</div></header>
<main><div class="wrap">
<form id="f" novalidate>
  <h2>What do you need?</h2>
  <div class="seg" id="rtype">
    <button type="button" data-v="emergency" class="on">Emergency — I need rescue now</button>
    <button type="button" data-v="planned">Planned vehicle movement</button>
  </div>
  <div id="schedwrap" style="display:none"><label for="sched">Date &amp; time for the planned movement *</label><input id="sched" type="datetime-local"></div>
  <label for="jtype">Situation</label><select id="jtype">
    <option value="breakdown">Breakdown</option><option value="no_start">Won&rsquo;t start</option>
    <option value="accident">Accident damage</option><option value="transport_move">Transport / move a vehicle</option>
  </select>
  <h2>Your vehicle</h2>
  <div class="row">
    <div><label for="vclass">Vehicle type</label><select id="vclass">
      <option value="car">Car</option><option value="suv_4x4">SUV / 4x4</option>
      <option value="van">Van</option><option value="motorcycle">Motorcycle</option>
      <option value="motorhome_large">Motorhome / large</option></select></div>
    <div><label for="reg">Registration</label><input id="reg" placeholder="AB12 CDE"></div>
  </div>
  <h2>Journey</h2>
  <label for="pickup">Pickup location (where the vehicle is) *</label><input id="pickup" placeholder="Street, town, landmark">
  <div class="row">
    <div><label for="ppost">Pickup postcode</label><input id="ppost" placeholder="SL2 5HG"></div>
    <div><label for="dpost">Destination postcode</label><input id="dpost" placeholder="SL1 1AA"></div>
  </div>
  <label for="dropoff">Destination (garage, home, buyer…) *</label><input id="dropoff" placeholder="Where should we take it?">
  <label for="miles">Approx. distance in miles (pickup to destination) *</label><input id="miles" type="number" min="0" max="2000" step="0.5" placeholder="e.g. 12">
  <div class="q" id="qbox">Your fixed price: <b id="qtotal"></b><div class="small" id="qdetail"></div></div>
  <h2>Quick triage — honest answers protect your price</h2>
  <label>Can the vehicle roll freely?</label><div class="tri" data-k="rolls_freely"><button type="button" data-v="true">Yes</button><button type="button" data-v="false">No</button></div>
  <label>Are all wheels attached and inflated?</label><div class="tri" data-k="wheels_attached"><button type="button" data-v="true">Yes</button><button type="button" data-v="false">No</button></div>
  <label>Is it in a multi-storey or underground car park?</label><div class="tri" data-k="multistorey_or_underground"><button type="button" data-v="true">Yes</button><button type="button" data-v="false">No</button></div>
  <label>Do you have the keys?</label><div class="tri" data-k="has_keys"><button type="button" data-v="true">Yes</button><button type="button" data-v="false">No</button></div>
  <label>Any accident damage affecting loading?</label><div class="tri" data-k="accident_damage_affects_loading"><button type="button" data-v="true">Yes</button><button type="button" data-v="false">No</button></div>
  <h2>Photo of your vehicle — required *</h2>
  <p class="small">Take or upload 1–4 clear photos of the vehicle and where it is. We describe the vehicle, damage and situation from your photo and put it in the description box for you — check it, correct anything wrong, and add anything missing. No photo, no booking: it protects your fixed price.</p>
  <input id="photos" type="file" accept="image/*" capture="environment" multiple>
  <div id="thumbs" style="display:flex;gap:8px;flex-wrap:wrap;margin-top:8px"></div>
  <button type="button" id="analyse" style="width:100%;padding:13px;margin-top:10px;border:0;border-radius:10px;background:var(--ink);color:#fff;font-size:16px;font-weight:700;cursor:pointer">📸 Describe my vehicle from photo</button>
  <div class="small" id="photostatus"></div>
  <label for="issue">Description — from your photo, edit freely *</label><textarea id="issue" rows="4" placeholder="Your photo description will appear here. Add anything it missed: what happened, keys, access, exact spot."></textarea>
  <h2>Your details</h2>
  <label for="name">Full name *</label><input id="name" autocomplete="name" required>
  <label for="phone">Mobile *</label><input id="phone" type="tel" autocomplete="tel" inputmode="tel" placeholder="07…" required>
  <label for="email">Email</label><input id="email" type="email" autocomplete="email">
  <label style="font-weight:400"><input type="checkbox" id="consent" style="width:auto"> I accept the <a href="/terms" target="_blank">Rescue Now terms</a>: Rescue Now is a booking platform only, my recovery contract is with the independent operator who attends, and damage or disputes are between me and that operator. I also agree Rescue Now can contact me about this request and I accept the pricing and attendance-fee terms above. *</label>
  <label style="font-weight:400"><input type="checkbox" id="contract_accepted" style="width:auto"> I accept and e-sign the <a href="/contract" target="_blank">Client–Operator Recovery Contract</a> with the independent operator who attends (Rescue Now is booking technology only, not a party). *</label>
  <label for="contract_signature_name">Type your full name to sign the contract *</label><input id="contract_signature_name" autocomplete="name" placeholder="Your full name = your electronic signature">
  <input class="hp" id="website" tabindex="-1" autocomplete="off">
  <button class="go" type="submit" id="go">Request my rescue</button>
  <div class="err" id="err"></div>
  <p class="small">Rescue Now is a booking platform, not breakdown-cover insurance and not the recovery operator. The operator who attends is an independent business responsible for the work; Rescue Now's role is booking, pricing and dispatch records. In a genuine emergency on a motorway or anywhere unsafe, call 999 first, then request us from a safe place.</p>
  <p class="small">Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</form>
<div class="ok" id="ok"></div>
</div></main>
<script>
let rtype="emergency"; const tri={};
document.querySelectorAll("#rtype button").forEach(b=>b.onclick=()=>{rtype=b.dataset.v;document.querySelectorAll("#rtype button").forEach(x=>x.classList.toggle("on",x===b));document.getElementById("schedwrap").style.display=rtype==="planned"?"block":"none";document.getElementById("go").textContent=rtype==="planned"?"Book my planned movement":"Request my rescue";quote();});
document.querySelectorAll(".tri").forEach(g=>{g.querySelectorAll("button").forEach(b=>b.onclick=()=>{tri[g.dataset.k]=b.dataset.v==="true";g.querySelectorAll("button").forEach(x=>x.classList.toggle("on",x===b));});});
async function quote(){const m=parseFloat(document.getElementById("miles").value);if(isNaN(m)||m<0)return;
 const r=await fetch("/quotes",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({vehicle_class:document.getElementById("vclass").value,distance_miles:m,tariff:rtype})});
 if(!r.ok)return;const d=await r.json();const q=d.quote||d;
 document.getElementById("qbox").style.display="block";
 document.getElementById("qtotal").textContent=q.total_gbp||("£"+(q.total_pence/100).toFixed(2));
 document.getElementById("qdetail").textContent="Fixed price for "+m+" miles. Dispatch confirms the exact distance and price by phone before dispatch.";}
document.getElementById("miles").addEventListener("change",quote);
document.getElementById("vclass").addEventListener("change",quote);

let photoData=[];let photoDescribed=false;
async function resizePhoto(file){return new Promise((res,rej)=>{const img=new Image();const url=URL.createObjectURL(file);
 img.onload=()=>{const scale=Math.min(1,1280/Math.max(img.width,img.height));const c=document.createElement("canvas");
 c.width=Math.round(img.width*scale);c.height=Math.round(img.height*scale);c.getContext("2d").drawImage(img,0,0,c.width,c.height);
 URL.revokeObjectURL(url);res(c.toDataURL("image/jpeg",0.82));};img.onerror=rej;img.src=url;});}
document.getElementById("photos").addEventListener("change",async e=>{
 const files=[...e.target.files].slice(0,4);photoData=[];photoDescribed=false;
 const th=document.getElementById("thumbs");th.innerHTML="";
 for(const f of files){try{const d=await resizePhoto(f);photoData.push(d);
  const im=document.createElement("img");im.src=d;im.style.cssText="width:76px;height:76px;object-fit:cover;border-radius:9px;border:1px solid var(--line)";th.appendChild(im);}catch(_){}}
 document.getElementById("photostatus").textContent=photoData.length?photoData.length+" photo(s) ready — tap Describe, then check the description.":"";});
document.getElementById("analyse").addEventListener("click",async()=>{
 const st=document.getElementById("photostatus");
 if(!photoData.length){st.textContent="Add at least one photo first — a photo is required.";return;}
 st.textContent="Describing your vehicle from the photo…";
 try{const r=await fetch("/api/v1/photo-describe",{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify({photos:photoData.map(d=>({mime_type:"image/jpeg",data_base64:d.split(",")[1]}))})});
 const d=await r.json().catch(()=>({}));
 if(!r.ok){st.textContent=(d.detail&&d.detail.message)||"Photo description unavailable — please type the description yourself; your photo is still attached to the request.";return;}
 const issue=document.getElementById("issue");
 issue.value=d.suggested_description||[d.vehicle_identification,d.damage_description,d.event_description].filter(Boolean).join(". ");
 if(d.registration_visible&&!document.getElementById("reg").value)document.getElementById("reg").value=d.registration_visible;
 photoDescribed=true;
 st.textContent="Done ("+(d.confidence||"")+" confidence). Check it carefully — correct anything wrong and add anything missing."+(d.safety_notes?" Safety: "+d.safety_notes:"")+((d.uncertainties&&d.uncertainties.length)?" Not visible: "+d.uncertainties.join("; "):"");
 }catch(_){st.textContent="Photo description unavailable — please type the description yourself.";}});
document.getElementById("f").addEventListener("submit",async e=>{e.preventDefault();
 const err=document.getElementById("err");err.style.display="none";
 if(!photoData.length){err.textContent="A photo of your vehicle is required — take or upload at least one photo above, then tap Describe.";err.style.display="block";document.getElementById("photos").scrollIntoView({behavior:"smooth"});return;}
 if(!document.getElementById("issue").value.trim()){err.textContent="Please add a description — tap Describe my vehicle from photo, then check and edit it.";err.style.display="block";return;}
 const sched=document.getElementById("sched").value;
 const body={name:document.getElementById("name").value.trim(),phone:document.getElementById("phone").value.trim(),
 email:document.getElementById("email").value.trim()||null,request_type:rtype,job_type:document.getElementById("jtype").value,
 vehicle_class:document.getElementById("vclass").value,vehicle_registration:document.getElementById("reg").value.trim()||null,
 pickup_location:document.getElementById("pickup").value.trim(),pickup_postcode:document.getElementById("ppost").value.trim()||null,
 dropoff_location:document.getElementById("dropoff").value.trim(),dropoff_postcode:document.getElementById("dpost").value.trim()||null,
 distance_miles:parseFloat(document.getElementById("miles").value),scheduled_at:rtype==="planned"&&sched?new Date(sched).toISOString():null,
 issue_description:document.getElementById("issue").value.trim()||null,photo_count:photoData.length,photo_described:photoDescribed,consent:document.getElementById("consent").checked,contract_accepted:document.getElementById("contract_accepted").checked,contract_signature_name:document.getElementById("contract_signature_name").value.trim()||null,
 website:document.getElementById("website").value||null,...tri};
 const r=await fetch("/rescue-requests",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)});
 const d=await r.json().catch(()=>({}));
 if(!r.ok){err.textContent=(d.detail||"Something went wrong — please check the form and try again.");err.style.display="block";return;}
 document.getElementById("f").style.display="none";const ok=document.getElementById("ok");ok.style.display="block";
 ok.innerHTML="<b>Request received — reference "+d.reference+"</b><br>"+d.message+"<br><br>Your fixed price: <b>"+(d.quote.total_gbp||"")+"</b><br><br>"+d.next_steps.map(s=>"• "+s).join("<br>")+(d.contract_url?'<br><br><a href="'+d.contract_url+'" target="_blank" style="font-weight:700">View / print your signed contract →</a>':"");});
</script></body></html>
"""

OPERATOR_SIGNUP_HTML = """<!DOCTYPE html>
<html lang="en-GB">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — Operator sign-up</title>
__RN_ICON_LINKS__
<style>
  :root{--navy:#0e1626;--navy2:#16233c;--amber:#ffb400;--ink:#101828;--mut:#5b6b82;--line:#d9e1ee;--ok:#0a7d4f;--err:#b3261e}
  *{box-sizing:border-box} body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;color:var(--ink);background:#eef2f8}
  .hero{background:linear-gradient(160deg,var(--navy),var(--navy2));color:#fff;padding:28px 20px 22px}
  .wrap{max-width:560px;margin:0 auto}
  .brand{font-weight:800;letter-spacing:.14em;font-size:13px;color:var(--amber)}
  h1{font-size:28px;line-height:1.15;margin:10px 0 8px}
  .sub{color:#c7d3e8;font-size:15px;line-height:1.5;margin:0}
  .deal{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:18px}
  .deal div{background:rgba(255,255,255,.07);border:1px solid rgba(255,255,255,.14);border-radius:12px;padding:10px 12px}
  .deal b{display:block;font-size:20px;color:#fff}.deal span{font-size:12.5px;color:#c7d3e8;line-height:1.35;display:block;margin-top:2px}
  .assure{margin-top:12px;background:rgba(255,180,0,.13);border:1px solid rgba(255,180,0,.45);border-radius:12px;padding:12px 14px;font-size:14px;line-height:1.5;color:#ffe9b0}
  .assure b{color:#fff}
  main{padding:18px 16px 40px}
  .steps{display:flex;gap:8px;margin:4px 0 14px;font-size:12.5px;color:var(--mut)}
  .steps span{flex:1;background:#fff;border:1px solid var(--line);border-radius:10px;padding:8px 10px}
  .steps b{color:var(--ink)}
  form{background:#fff;border:1px solid var(--line);border-radius:16px;padding:18px 16px}
  h2{font-size:16px;margin:18px 0 10px} h2:first-child{margin-top:0}
  label{display:block;font-size:13.5px;font-weight:600;margin:12px 0 5px}
  input,select,textarea{width:100%;padding:11px 12px;border:1px solid var(--line);border-radius:10px;font-size:16px;background:#fff}
  .row{display:grid;grid-template-columns:1fr 1fr;gap:10px}
  .checks{display:flex;flex-wrap:wrap;gap:8px;margin-top:6px}
  .checks label{font-weight:500;margin:0;display:flex;gap:6px;align-items:center;border:1px solid var(--line);border-radius:999px;padding:7px 11px;font-size:13.5px}
  .checks input{width:auto}
  .hint{font-size:12.5px;color:var(--mut);margin-top:4px;line-height:1.4}
  .consent{display:flex;gap:10px;align-items:flex-start;margin-top:16px;font-size:13.5px;line-height:1.45}
  .consent input{width:20px;height:20px;margin-top:1px;flex:none}
  button{width:100%;margin-top:18px;background:var(--amber);color:#141414;border:0;border-radius:12px;padding:15px;font-size:17px;font-weight:800;cursor:pointer}
  button:disabled{opacity:.55}
  .err{display:none;margin-top:12px;background:#fdecea;color:var(--err);border:1px solid #f3c2bf;border-radius:10px;padding:10px 12px;font-size:14px;line-height:1.45}
  .hp{position:absolute;left:-9999px;top:-9999px}
  .done{display:none;background:#fff;border:1px solid var(--line);border-radius:16px;padding:22px 18px;text-align:left}
  .done .ref{font-size:30px;font-weight:800;letter-spacing:.06em;color:var(--navy);background:#fff7e0;border:1px dashed var(--amber);border-radius:12px;padding:12px;text-align:center;margin:12px 0}
  .done li{margin:7px 0;line-height:1.45;font-size:15px}
  .foot{font-size:12.5px;color:var(--mut);line-height:1.5;margin-top:14px;text-align:center}
</style>
</head>
<body>
<header class="hero"><div class="wrap">
  <div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE NOW · OPERATORS</span></div>
  <h1>Get paid to rescue.<br>Sign up in 2 minutes.</h1>
  <p class="sub">Recovery jobs across the UK in your own area, sent to you by dispatch. Wherever you are based — England, Scotland, Wales or Northern Ireland — register and we will send jobs near you. No joining fee, no exclusivity — take jobs when you're free.</p>
  <div class="deal">
    <div><b>75%</b><span>of every job price is yours, paid weekly</span></div>
    <div><b>£67.50</b><span>minimum emergency job pays you £67.50 (75% of £90)</span></div>
    <div><b>£75 / £55</b><span>emergency / planned base, first 5 miles included</span></div>
    <div><b>£48.75</b><span>minimum planned job pays you £48.75 (75% of £65)</span></div>
  </div>
  <div class="assure"><b>You won't drive out for nothing.</b> If a customer misdescribes the vehicle and the job can't be done, you still get the attendance payment — <b>£67.50 to you</b> on emergency jobs (£48.75 planned) — backed by the customer's card pre-authorisation. Just send arrival photos showing the real condition.</div>
  <div class="assure" style="background:#eef2f7;border-color:#c4d0de;color:#33475e"><b>Independent operators:</b> you work as your own business — the recovery contract is between you and the customer, and you are responsible for the work, your insurance, any damage or disputes, and your own taxes (income tax, NI, VAT) on your 75%. Rescue Now provides bookings, fixed pricing and dispatch records; it is not liable for disputes between operators and customers, and the standard 75/25 split applies to every charge (jobs, cancellations and attendance fees alike) so the platform never subsidises a job.</div>
</div></header>
<main><div class="wrap">
  <div class="steps"><span><b>Step 1</b> — register here (2 min)</span><span><b>Step 2</b> — Mario messages you for licence + insurance photos</span></div>
  <form id="f" novalidate>
    <h2>About you</h2>
    <label for="name">Full name *</label><input id="name" autocomplete="name" required>
    <label for="phone">Mobile (WhatsApp) *</label><input id="phone" type="tel" autocomplete="tel" inputmode="tel" placeholder="07…" required>
    <label for="email">Email</label><input id="email" type="email" autocomplete="email">
    <div class="row">
      <div><label for="base">Base town / postcode *</label><input id="base" placeholder="e.g. Manchester M1" required></div>
      <div><label for="radius">Radius you'll travel (miles)</label><input id="radius" type="number" min="5" max="200" value="30"></div>
    </div>
    <label for="hours">Hours you're usually available</label><input id="hours" placeholder="e.g. Mon–Sat 07:00–19:00, nights OK">
    <h2>Your vehicle</h2>
    <div class="row">
      <div><label for="vtype">Vehicle type *</label><select id="vtype">
        <option value="flatbed">Flatbed / slide-bed</option><option value="tilt_slide">Tilt &amp; slide</option>
        <option value="spec_lift">Spec lift</option><option value="trailer_4x4">4x4 + trailer</option>
        <option value="motorcycle_carrier">Motorcycle carrier</option><option value="other">Other</option></select></div>
      <div><label for="reg">Registration *</label><input id="reg" placeholder="AB12 CDE" required></div>
    </div>
    <div class="row">
      <div><label for="make">Make</label><input id="make" placeholder="e.g. Iveco"></div>
      <div><label for="model">Model</label><input id="model" placeholder="e.g. Daily"></div>
    </div>
    <div class="row">
      <div><label for="payload">Max payload (kg)</label><input id="payload" type="number" min="1" placeholder="e.g. 3500"></div>
      <div><label for="mot">MOT expiry (optional here)</label><input id="mot" type="date"></div>
    </div>
    <label>Kit on board</label>
    <div class="checks">
      <label><input type="checkbox" id="winch"> Winch</label>
      <label><input type="checkbox" id="jump"> Jump pack</label>
      <label><input type="checkbox" id="straps"> Straps</label>
      <label><input type="checkbox" id="skates"> Skates / dollies</label>
      <label><input type="checkbox" id="motorway"> Motorway work</label>
    </div>
    <h2>The bare legal minimum — that's all we ask</h2>
    <div class="assure" style="background:#eef7ee;border-color:#b7e2c2;color:#23402e;margin:0 0 6px">
    <b>To be eligible you only need:</b><br>
    ✓ Driving licence for your truck's weight (B up to 3,500kg · C1 to 7,500kg · C above; +E for heavier trailers)<br>
    ✓ Motor insurance that covers hire-and-reward recovery work<br>
    ✓ A roadworthy, taxed truck with valid MOT / annual test<br>
    <span style="font-size:13px">That's it. No PAS 43, no IVR membership, no DBS, no joining fee — those are contract extras, not law. Vehicles-carried cover isn't a legal must either, but tell us your limit below: it decides which cars we can send you (and Mario may require it for higher-value jobs). Genuine breakdown recovery needs no operator licence; planned moves of vehicles that aren't broken down can need one if your truck is over 3,500kg — tell us if you hold one, and we'll only send planned work you're legal for.</span></div>
    <h2>Licence &amp; insurance</h2>
    <label>Licence categories</label>
    <div class="checks" id="cats">
      <label><input type="checkbox" value="B"> B</label><label><input type="checkbox" value="B+E"> B+E</label>
      <label><input type="checkbox" value="C1"> C1</label><label><input type="checkbox" value="C1+E"> C1+E</label>
      <label><input type="checkbox" value="C"> C</label><label><input type="checkbox" value="C+E"> C+E</label>
    </div>
    <div class="row">
      <div><label for="licexp">Licence expiry</label><input id="licexp" type="date"></div>
      <div><label for="hrexp">Hire-and-reward insurance expiry</label><input id="hrexp" type="date"></div>
    </div>
    <label for="carried">Vehicles-carried cover limit (£) — optional, but helps us match jobs</label><input id="carried" type="number" min="0" placeholder="e.g. 50000">
    <div class="checks"><label><input type="checkbox" id="declare"> I hold hire-and-reward insurance for recovery work</label></div>
    <p class="hint">No documents, no dispatch — Mario checks your licence and insurance photos before your first job. That's what keeps the work legit for everyone.</p>
    <label for="invite">Invite code (only if Mario gave you one)</label><input id="invite" autocomplete="off">
    <input class="hp" id="website" tabindex="-1" autocomplete="off" aria-hidden="true">
    <div class="consent"><input type="checkbox" id="consent"><span>I accept the <a href="/terms" target="_blank">Rescue Now terms</a>: I am an independent operator, the recovery contract is between me and the customer, and I alone am responsible for my work, insurance, licences, damage, disputes and my own taxes (income tax, NI, VAT) on the 75% I am paid. I'm happy for Rescue Now to store these details and contact me about operator work. I confirm the documents I upload are genuine, I will keep my licence and insurance continuously in force, I will tell Rescue Now before they change, are cancelled or expire, and I understand I won't be dispatched until my documents have been checked and approved — or while any of them is out of date. *</span></div>
    <div class="consent"><input type="checkbox" id="contract_accepted"><span>I accept and e-sign the standing <a href="/contract" target="_blank">Client–Operator Recovery Contract</a> for every job I accept (Rescue Now is booking technology only, not a party), and I will e-sign again per job when dispatched. *</span></div>
    <label for="contract_signature_name">Type your full name to sign *</label><input id="contract_signature_name" autocomplete="name" placeholder="Your full name = your electronic signature">
    <div class="err" id="err"></div>
    <button id="go" type="submit">Register as an operator</button>
  </form>
  <section class="done" id="done">
    <h2 style="margin-top:0">You're registered.</h2>
    <p style="margin:0">Your operator reference:</p>
    <div class="ref" id="ref"></div>
    <p style="margin:0 0 6px">What happens next:</p>
    <ol id="next" style="margin:0;padding-left:20px"></ol>
    <p class="hint" style="margin-top:12px">Keep your phone handy — Mario will message you on WhatsApp for your licence and insurance photos, usually the same day.</p>
  </section>
  <p class="foot">Rescue Now · UK-wide operator network building · Prices: emergency £75 base/£90 minimum, planned £55 base/£65 minimum, first 5 miles included, then per mile by vehicle, out-of-hours uplift, cancellation fee once you're en route. Operators keep 75%, paid weekly. <a href="/terms">Terms: liability &amp; taxes</a> · <a href="/contract">Client–Operator Contract</a><br>Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</div></main>
<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<script>
const $=id=>document.getElementById(id);
$("f").addEventListener("submit",async e=>{
  e.preventDefault();
  const err=$("err"); err.style.display="none";
  const cats=[...document.querySelectorAll("#cats input:checked")].map(i=>i.value);
  const num=v=>{const n=parseInt(v,10);return isNaN(n)?null:n};
  const body={
    name:$("name").value.trim(), phone:$("phone").value.trim(), email:$("email").value.trim()||null,
    base_area:$("base").value.trim(), service_radius_miles:num($("radius").value)||30,
    hours_text:$("hours").value.trim()||null, licence_categories:cats,
    licence_expiry:$("licexp").value||null, hire_reward_expiry:$("hrexp").value||null,
    vehicles_carried_limit_gbp:num($("carried").value), declares_hire_reward:$("declare").checked,
    vehicle_type:$("vtype").value, vehicle_make:$("make").value.trim()||null, vehicle_model:$("model").value.trim()||null,
    registration:$("reg").value.trim(), mot_expiry:$("mot").value||null, max_payload_kg:num($("payload").value),
    has_winch:$("winch").checked, has_jump_pack:$("jump").checked, has_straps:$("straps").checked,
    has_skates:$("skates").checked, motorway_work:$("motorway").checked,
    consent:$("consent").checked, contract_accepted:$("contract_accepted").checked, contract_signature_name:$("contract_signature_name").value.trim()||null, invite_code:$("invite").value.trim()||null, website:$("website").value
  };
  if(!body.name||!body.phone||!body.base_area||!body.registration){err.textContent="Please fill in your name, mobile, base area and vehicle registration.";err.style.display="block";return}
  if(!body.consent){err.textContent="Please tick the consent box so we can register you.";err.style.display="block";return}
  const go=$("go"); go.disabled=true; go.textContent="Registering…";
  try{
    const r=await fetch("/operator-signups",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)});
    const d=await r.json().catch(()=>({}));
    if(!r.ok){throw new Error(d.detail||"Something went wrong — please try again.")}
    $("ref").textContent=d.reference;
    $("next").innerHTML=(d.next_steps||[]).map(s=>"<li>"+s+"</li>").join("")+'<li><a href="/operator-documents?ref='+encodeURIComponent(d.reference)+'" style="font-weight:700">Upload your documents now →</a></li>';
    $("f").style.display="none"; document.querySelector(".steps").style.display="none";
    $("done").style.display="block"; window.scrollTo({top:0,behavior:"smooth"});
  }catch(ex){err.textContent=ex.message;err.style.display="block";go.disabled=false;go.textContent="Register as an operator"}
});
</script>
</body>
</html>
"""



OPERATOR_DOCUMENTS_HTML = """<!DOCTYPE html>
<html lang="en-GB">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — Upload your documents</title>
__RN_ICON_LINKS__
<style>
  :root{--navy:#0e1626;--amber:#ffb400;--ink:#101828;--mut:#5b6b82;--line:#d9e1ee;--ok:#0a7d4f;--err:#b3261e}
  *{box-sizing:border-box} body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;color:var(--ink);background:#eef2f8}
  header{background:var(--navy);color:#fff;padding:22px 18px} header h1{margin:0;font-size:22px} header p{margin:6px 0 0;color:#c8d4ea;font-size:14px}
  main{max-width:560px;margin:0 auto;padding:18px 14px 40px}
  .card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px;margin-bottom:14px}
  label{display:block;font-weight:600;font-size:14px;margin:12px 0 5px}
  input,select{width:100%;padding:11px;border:1px solid var(--line);border-radius:9px;font-size:16px;background:#fff}
  input[type=file]{padding:9px}
  button{width:100%;padding:14px;border:0;border-radius:10px;background:var(--amber);color:#141414;font-size:16px;font-weight:700;margin-top:16px;cursor:pointer}
  button:disabled{opacity:.55}
  .hint{color:var(--mut);font-size:13px;margin-top:4px}
  .err{display:none;background:#fdecea;color:var(--err);border:1px solid #f5c6c0;padding:10px 12px;border-radius:9px;font-size:14px;margin-top:12px}
  .ok{display:none;background:#e8f7f0;color:var(--ok);border:1px solid #bfe6d4;padding:10px 12px;border-radius:9px;font-size:14px;margin-top:12px}
  .docrow{display:flex;justify-content:space-between;align-items:center;padding:9px 0;border-bottom:1px solid var(--line);font-size:14px}
  .badge{font-weight:700;font-size:12px;padding:3px 9px;border-radius:99px;background:#eef2f8;color:var(--mut)}
  .badge.done{background:#e8f7f0;color:var(--ok)}
</style>
</head>
<body>
<header><div style="display:flex;align-items:center;gap:12px">__RN_LOGO__<h1>Rescue Now — documents</h1></div><p>Just two things: licence + hire-and-reward insurance. That is the legal minimum — everything else is optional.</p></header>
<main>
  <div class="card">
    <label for="ref">Your reference (e.g. RN-ABC123)</label>
    <input id="ref" autocomplete="off" placeholder="RN-">
    <label for="phone">Mobile number you registered with</label>
    <input id="phone" inputmode="tel" autocomplete="tel" placeholder="07...">
    <div id="status" style="margin-top:10px"></div>
  </div>
  <div class="card">
    <label for="doctype">Document</label>
    <select id="doctype">
      <option value="driving_licence">Driving licence (front photo)</option>
      <option value="insurance_certificate">Hire-and-reward insurance certificate</option>
      <option value="mot_certificate">MOT certificate (optional)</option>
      <option value="other">Other document (e.g. vehicle weight plate)</option>
    </select>
    <label for="file">Photo or PDF</label>
    <input id="file" type="file" accept="image/*,.pdf">
    <div class="hint">Clear, readable photo, whole document in frame. Max 10 MB. Your documents are stored privately and only used to verify you for dispatch.</div>
    <button id="go" type="button">Upload document</button>
    <div class="err" id="err"></div>
    <div class="ok" id="ok"></div>
  </div>
  <p class="hint">Once your licence and insurance are uploaded, Mario verifies them and activates you. Nobody is dispatched before verification.</p>
</main>
<script>
const $=id=>document.getElementById(id);
const q=new URLSearchParams(location.search); if(q.get("ref")){$("ref").value=q.get("ref")}
const LABELS={driving_licence:"Driving licence",insurance_certificate:"Hire-and-reward insurance",mot_certificate:"MOT certificate (optional)",other:"Other"};
async function refresh(){
  const ref=$("ref").value.trim(), phone=$("phone").value.trim();
  if(!ref||!phone){$("status").innerHTML="";return}
  try{
    const r=await fetch("/operator-documents/status?reference="+encodeURIComponent(ref)+"&phone="+encodeURIComponent(phone));
    const d=await r.json().catch(()=>({}));
    if(!r.ok){$("status").innerHTML='<span class="hint">Reference + mobile not recognised yet.</span>';return}
    const have=new Set((d.documents||[]).map(x=>x.doc_type));
    $("status").innerHTML=["driving_licence","insurance_certificate","mot_certificate"].map(t=>
      '<div class="docrow"><span>'+LABELS[t]+'</span><span class="badge'+(have.has(t)?" done":"")+'">'+(have.has(t)?"Uploaded ✓":(t==="mot_certificate"?"Optional":"Needed"))+'</span></div>').join("");
  }catch(e){}
}
$("ref").addEventListener("change",refresh); $("phone").addEventListener("change",refresh);
$("go").addEventListener("click",async()=>{
  const err=$("err"),ok=$("ok"); err.style.display="none"; ok.style.display="none";
  const ref=$("ref").value.trim(), phone=$("phone").value.trim(), f=$("file").files[0];
  if(!ref||!phone){err.textContent="Enter your reference and mobile number first.";err.style.display="block";return}
  if(!f){err.textContent="Choose a photo or PDF to upload.";err.style.display="block";return}
  const fd=new FormData(); fd.append("reference",ref); fd.append("phone",phone); fd.append("doc_type",$("doctype").value); fd.append("file",f);
  const go=$("go"); go.disabled=true; go.textContent="Uploading…";
  try{
    const r=await fetch("/operator-documents",{method:"POST",body:fd});
    const d=await r.json().catch(()=>({}));
    if(!r.ok){throw new Error(d.detail||"Upload failed — please try again.")}
    ok.textContent="Uploaded ✓ "+(LABELS[d.doc_type]||d.doc_type)+" received for "+d.reference+". Upload the next document, or you're done if both are in.";
    ok.style.display="block"; $("file").value=""; refresh();
  }catch(ex){err.textContent=ex.message;err.style.display="block"}
  go.disabled=false; go.textContent="Upload document";
});
refresh();
</script>
</body>
</html>
"""

# --------------------------------------------------------------------------
# App factory
# --------------------------------------------------------------------------

HOME_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — fixed-price vehicle rescue across the UK</title>
__RN_ICON_LINKS__
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css">
<meta name="description" content="Instant fixed-price vehicle rescue and planned movements across the UK — England, Scotland, Wales and Northern Ireland. No membership. Quote, coverage, payload and breakdown tools.">
<style>
:root{--ink:#101c2a;--accent:#e8590c;--accent2:#ffb37a;--line:#d8dee6;--mut:#5a6a7a;--bg:#f4f6f9;--ok:#137333}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--ink);background:var(--bg)}
header{background:linear-gradient(160deg,#101c2a,#1e344d);color:#fff;padding:22px 16px 18px}
.wrap{max-width:760px;margin:0 auto}
.brand{font-weight:800;letter-spacing:.08em}.brand span{color:var(--accent2)}
h1{font-size:30px;line-height:1.12;margin:10px 0 8px}.sub{color:#c7d2df;line-height:1.5;margin:0 0 14px}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:8px}.stats div{background:#ffffff14;border-radius:10px;padding:10px}
.stats b{display:block;font-size:19px;color:var(--accent2)}.stats span{font-size:11.5px;color:#c7d2df;line-height:1.3}
.cta{display:flex;gap:8px;margin-top:14px}.cta a{flex:1;text-align:center;padding:14px;border-radius:10px;font-weight:700;text-decoration:none}
.cta .go{background:var(--accent);color:#fff}.cta .alt{background:#fff;color:var(--ink)}
nav.tabs{position:sticky;top:0;background:#fff;border-bottom:1px solid var(--line);display:flex;overflow-x:auto;z-index:5}
nav.tabs button{flex:1;min-width:92px;padding:13px 6px;border:0;background:none;font-size:14px;font-weight:600;color:var(--mut);cursor:pointer;border-bottom:3px solid transparent}
nav.tabs button.on{color:var(--accent);border-bottom-color:var(--accent)}
main{padding:16px 16px 44px}.panel{display:none}.panel.on{display:block}
.card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:16px;margin-bottom:12px}
.card h2{font-size:18px;margin:0 0 6px}.card p{color:var(--mut);line-height:1.5;font-size:14.5px}
label{display:block;font-size:13.5px;font-weight:600;margin:12px 0 4px}
input,select{width:100%;padding:11px;border:1px solid var(--line);border-radius:9px;font-size:16px;background:#fff}
input[type=range]{padding:0}.row{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.out{background:#f0f6ff;border:1px solid #c9dcf5;border-radius:10px;padding:12px 14px;margin-top:14px;font-size:15px;line-height:1.55}
.out b.big{font-size:26px}.out table{width:100%;border-collapse:collapse;font-size:14px}
.out td{padding:3px 0}.out td:last-child{text-align:right;font-weight:600}
button.act{width:100%;padding:13px;margin-top:14px;border:0;border-radius:10px;background:var(--ink);color:#fff;font-size:15px;font-weight:700;cursor:pointer}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:10px}.tile{background:#fff;border:1px solid var(--line);border-radius:12px;padding:14px;text-decoration:none;color:var(--ink)}
.tile b{display:block;margin-bottom:4px}.tile span{font-size:13px;color:var(--mut);line-height:1.4}
details{border-bottom:1px solid var(--line);padding:10px 0}summary{font-weight:600;cursor:pointer}
details p{font-size:14.5px}.check label{font-weight:400;display:flex;gap:10px;align-items:flex-start;margin:10px 0}
.check input{width:auto;margin-top:3px}.small{font-size:12.5px;color:var(--mut);line-height:1.5}
@media(max-width:560px){.stats{grid-template-columns:1fr 1fr}h1{font-size:26px}}
</style></head><body>
<header><div class="wrap">
<div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE <span>NOW</span></span></div>
<h1>Broken down anywhere in the UK? Fixed price. No membership.</h1>
<p class="sub">Instant quote below, honest tools, and a local operator — documents checked and approved by us — dispatched once you confirm. UK-wide across England, Scotland, Wales and Northern Ireland — our nationwide network is building, so availability depends on approved operators near you. We never promise a truck where none is approved.</p>
<div class="stats">
<div><b>£90</b><span>emergency minimum fare</span></div>
<div><b>£65</b><span>planned movement minimum</span></div>
<div><b>Fixed</b><span>price before dispatch, no bidding</span></div>
<div><b>75%</b><span>of every job to the operator</span></div>
</div>
<div class="cta"><a class="go" href="/request-rescue">Request rescue</a><a class="alt" href="/operator-signup">Drive with us</a></div>
</div></header>
<nav class="tabs" role="tablist">
<button class="on" data-t="quote">Quote</button><button data-t="coverage">Coverage</button>
<button data-t="map">Live map</button><button data-t="tools">Driver tools</button><button data-t="operators">Operators</button><button data-t="help">Help</button>
</nav>
<main><div class="wrap">

<section class="panel on" id="p-quote">
<div class="card"><h2>Instant fixed-price quote</h2>
<p>Same pricing engine dispatch uses. Emergency: £75 base incl. 5 miles, £90 minimum, +25% out of hours. Planned (booked ahead): £55 base, £65 minimum, cheaper per-mile. Cheaper long rate after 30 miles on both.</p>
<label>Job type</label><select id="qt"><option value="emergency">Emergency — need rescue now</option><option value="planned">Planned movement — booked ahead, cheaper</option></select>
<label>Vehicle</label><select id="qv"><option value="car">Car</option>
<option value="suv_4x4">SUV / 4x4</option><option value="van">Van</option>
<option value="motorcycle">Motorcycle</option><option value="motorhome_large">Motorhome / large</option></select>
<label>Distance: <span id="qmiles">12</span> miles</label>
<input type="range" id="qm" min="1" max="150" value="12">
<div class="out" id="qout">Calculating…</div>
<button class="act" onclick="location.href='/request-rescue'">Book at this price →</button>
<p class="small">Dispatch confirms exact distance before sending an operator. Misdescription/no-show attendance fee £90 emergency / £65 planned; cancellation once en route £25 / £20.</p></div>
<div class="grid">
<a class="tile" href="/request-rescue"><b>Emergency rescue</b><span>Breakdown, no-start, accident damage.</span></a>
<a class="tile" href="/request-rescue"><b>Planned movement</b><span>Auction, garage, buyer, non-runner moves.</span></a>
</div></section>

<section class="panel" id="p-coverage">
<div class="card"><h2>Coverage checker</h2>
<p>Requests are accepted UK-wide. Enter any UK pickup postcode — England, Scotland, Wales or Northern Ireland — to see where you stand, honestly.</p>
<label>Pickup postcode</label><input id="pc" placeholder="e.g. SL1, M1, EH1, CF10" autocomplete="postal-code">
<button class="act" id="pcbtn">Check coverage</button><div class="out" id="pcout" style="display:none"></div></div>
<div class="card"><h2>How it works</h2><p>1. Quote instantly. 2. Request with honest triage answers. 3. Dispatch confirms price and operator. 4. Operator attends — your contract is with that independent operator; Rescue Now keeps the booking, price and photo record.</p></div>
</section>


<section class="panel" id="p-map">
<div class="card"><h2>Operators live across the UK</h2>
<p>Approved operators who choose to share their location appear here as approximate areas (about 1km — never exact, no names or plates). Refreshes every 30 seconds.</p>
<div id="livemap" style="height:380px;border-radius:12px;border:1px solid var(--line);z-index:0"></div>
<div class="out" id="mapout">Loading live operators…</div>
<button class="act" id="myloc">📍 Show my location</button>
<p class="small">Map © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap contributors</a>. No marker does not mean no help — request a rescue and dispatch confirms honestly.</p></div>
</section>

<section class="panel" id="p-tools">

<div class="card"><h2>Operator: share my live location</h2>
<p>Opt-in only. While on, your position is sent every 20 seconds so dispatch can send you the nearest jobs; customers only ever see an approximate ~1km area, never your exact position, name or plate. Switch off any time — you disappear from the map.</p>
<label>Your operator reference</label><input id="opref" placeholder="RN-XXXXXX">
<button class="act" id="sharebtn">Start sharing</button>
<div class="out" id="shareout" style="display:none"></div>
<p class="small">Driving somewhere? Use <a href="/navigate"><b>driver navigation</b></a> — live speed, ETA, speed-limit and camera alerts.</p></div>
<div class="card check"><h2>Broken down? Do this first</h2>
<label><input type="checkbox"> Hazards on, wheels straight, handbrake on</label>
<label><input type="checkbox"> Everyone out, behind the barrier / well off the road</label>
<label><input type="checkbox"> Triangle 45m back if safe (not on motorway)</label>
<label><input type="checkbox"> Note your exact location: road, direction, nearest junction/landmark</label>
<label><input type="checkbox"> Unsafe or motorway live lane? Call 999 first</label>
<label><input type="checkbox"> Then request rescue with honest triage answers</label></div>
<div class="card"><h2>Payload checker</h2><p>Can a 3.5t recovery truck legally carry your vehicle?</p>
<div class="row"><div><label>Truck max (kg)</label><input id="gvw" type="number" value="3500"></div>
<div><label>Truck empty (kg)</label><input id="kerb" type="number" value="2160"></div></div>
<label>Your vehicle weight (kg)</label><input id="vw" type="number" placeholder="e.g. 1450">
<div class="out" id="payout">Enter your vehicle weight.</div></div>
<div class="card"><h2>MOT / tax reminder</h2><p>Save a date on this device; we'll show days left whenever you return.</p>
<label>MOT due</label><input id="mot" type="date"><div class="out" id="motout"></div></div>
<div class="card"><h2>Trip fuel cost</h2>
<div class="row"><div><label>Miles</label><input id="fm" type="number" value="100"></div>
<div><label>MPG</label><input id="fmpg" type="number" value="40"></div></div>
<label>Fuel £/litre</label><input id="fp" type="number" step="0.01" value="1.45">
<div class="out" id="fout"></div></div>
</section>

<section class="panel" id="p-operators">
<div class="card"><h2>Operator earnings calculator</h2>
<p>75% of every charge — jobs, cancellations and attendance fees. Paid weekly. No subsidies, no surprises. Operators wanted UK-wide: England, Scotland, Wales and Northern Ireland — jobs in your own area.</p>
<label>Jobs per week: <span id="oj">8</span></label><input type="range" id="ojr" min="1" max="40" value="8">
<label>Average job price £</label><input id="op" type="number" value="110">
<div class="out" id="oout"></div>
<button class="act" onclick="location.href='/operator-signup'">Register as an operator →</button>
<p class="small">No operator is dispatchable until licence and hire-and-reward insurance are checked and approved. Already registered? <a href="/operator-documents">Upload documents</a>.</p></div>
</section>

<section class="panel" id="p-help">
<div class="card"><h2>Questions, answered straight</h2>
<details><summary>Is this breakdown-cover insurance?</summary><p>No. Rescue Now is a booking and dispatch platform, pay-per-job, no membership. The attending independent operator is responsible for the recovery work.</p></details>
<details><summary>Why is the price fixed?</summary><p>Published tariffs: emergency £75 base/£90 minimum, planned £55 base/£65 minimum, first 5 miles included, per-mile by vehicle, long rate after 30 miles. No bidding, no waiting for quotes. In severe weather an adverse-weather uplift of +15% may apply during Met Office weather warnings affecting your pickup area — it is always shown itemised in your quote before you book, and combined with any out-of-hours uplift the total uplift never exceeds +25%.</p></details>
<details><summary>What if my vehicle description is wrong?</summary><p>We may re-quote on arrival. If the job can't proceed due to misdescription, wrong location or no-show, the attendance fee applies (£90 emergency / £65 planned).</p></details>
<details><summary>Where do you cover?</summary><p>All across the UK — England, Scotland, Wales and Northern Ireland. Requests are accepted UK-wide and matched where a local operator whose documents we have checked and approved is available. Our nationwide network is building, so availability varies by area and we never promise a truck where none is approved. Use the coverage checker with any UK postcode.</p></details>
<details><summary>Who is liable if my vehicle is damaged?</summary><p>The independent operator who attends — your recovery contract is with them, and damage or disputes are between you and that operator (and their insurer). Rescue Now is booking technology only; we can pass messages and share the booking record, but we are not liable for the job. See our <a href="/terms">terms</a>.</p></details>
<details><summary>Who pays tax on a job?</summary><p>Each side pays its own. Operators keep 75% of every charge and are solely responsible for their income tax, National Insurance and VAT. Customers are responsible for any tax or charge that is legally theirs.</p></details>
<details><summary>Are operators checked?</summary><p>Yes. Before any operator is dispatched, we check their driving licence and hire-and-reward insurance certificate and record the date we checked them. Operators must keep their cover in force and tell us before it changes or expires, and an operator whose documents are out of date is not dispatched. The operator stays responsible for their own insurance at all times — see our <a href="/terms">terms</a>.</p></details>
</div></section>
<p class="small">Rescue Now is a booking platform, not breakdown-cover insurance and not the recovery operator. Damage, disputes and taxes sit with the customer and operator — see our <a href="/terms">terms</a> and the <a href="/contract">client–operator contract</a> both sides e-sign. In a genuine emergency call 999 first.</p>
<p class="small">Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</div></main>
<script>
const $=id=>document.getElementById(id);
document.querySelectorAll("nav.tabs button").forEach(b=>b.onclick=()=>{
 document.querySelectorAll("nav.tabs button").forEach(x=>x.classList.toggle("on",x===b));
 document.querySelectorAll(".panel").forEach(p=>p.classList.toggle("on",p.id==="p-"+b.dataset.t));});
const gbp=p=>"£"+(p/100).toFixed(2);
async function quote(){const m=+$("qm").value;$("qmiles").textContent=m;
 const r=await fetch("/quotes",{method:"POST",headers:{"Content-Type":"application/json"},
 body:JSON.stringify({vehicle_class:$("qv").value,distance_miles:m,tariff:$("qt").value})});
 if(!r.ok){$("qout").textContent="Quote unavailable — try the request form.";return}
 const q=(await r.json()).quote;
 $("qout").innerHTML='<b class="big">'+gbp(q.total_pence)+'</b> fixed price<table>'+
 '<tr><td>Base (first 5 miles)</td><td>'+gbp(q.base_fee_pence)+'</td></tr>'+
 '<tr><td>Mileage ('+q.charged_miles+' charged miles)</td><td>'+gbp(q.mileage_pence)+'</td></tr>'+
 (q.weather_uplift_pence?'<tr><td>Out-of-hours uplift</td><td>'+gbp(q.ooh_uplift_pence||0)+'</td></tr><tr><td>Adverse weather uplift (+'+q.weather_uplift_pct+'%)'+(q.weather_reason?' — '+q.weather_reason:'')+'</td><td>'+gbp(q.weather_uplift_pence)+'</td></tr>':(q.uplift_pence?'<tr><td>Out-of-hours uplift</td><td>'+gbp(q.uplift_pence)+'</td></tr>':''))+
 (q.extras_pence?'<tr><td>Minimum-fare adjustment</td><td>'+gbp(q.extras_pence)+'</td></tr>':'')+
 '<tr><td>Cancellation once en route</td><td>'+gbp(q.cancellation_fee_pence)+'</td></tr></table>';}
$("qm").oninput=quote;$("qv").onchange=quote;$("qt").onchange=quote;quote();
$("pcbtn").onclick=()=>{const pc=$("pc").value.trim().toUpperCase().replace(/\s+/g," ");
 const valid=/^[A-Z]{1,2}\d[A-Z\d]?\s*\d[A-Z]{2}$/.test(pc)||/^[A-Z]{1,2}\d[A-Z\d]?$/.test(pc);
 $("pcout").style.display="block";
 $("pcout").innerHTML=valid
 ?"<b style='color:var(--ok)'>UK-wide request accepted for "+pc+".</b> Rescue Now covers England, Scotland, Wales and Northern Ireland. Our nationwide network is building, so availability depends on approved local operators near you — send the request and dispatch confirms honestly whether an approved operator can cover you, at the fixed price, before anything is dispatched. We never promise a truck where none is approved."
 :"<b>Enter a valid UK postcode</b> (e.g. SL1, M1 1AA, EH1 1AA, CF10 1AA) and we'll check it UK-wide.";};
function payload(){const cap=+$("gvw").value-+$("kerb").value,v=+$("vw").value;
 $("payout").innerHTML=!v?"Payload available: <b>"+cap+" kg</b>. Enter your vehicle weight."
 :v<=cap?"<b style='color:var(--ok)'>Fits.</b> "+v+" kg within "+cap+" kg payload ("+(cap-v)+" kg spare)."
 :"<b style='color:#b3261e'>Overweight.</b> "+v+" kg exceeds "+cap+" kg payload by "+(v-cap)+" kg — needs a bigger truck.";}
["gvw","kerb","vw"].forEach(id=>$(id).oninput=payload);payload();
const mot=$("mot");mot.value=localStorage.getItem("rn_mot")||"";
function motOut(){if(!mot.value){$("motout").textContent="No date saved yet.";return}
 localStorage.setItem("rn_mot",mot.value);
 const d=Math.ceil((new Date(mot.value)-new Date())/864e5);
 $("motout").innerHTML=d<0?"<b style='color:#b3261e'>MOT expired "+(-d)+" days ago.</b>"
 :"<b>"+d+" days</b> until MOT due ("+mot.value+").";}
mot.onchange=motOut;motOut();
function fuel(){const l=(+$("fm").value/+$("fmpg").value)*4.54609;
 $("fout").innerHTML="Fuel needed <b>"+l.toFixed(1)+" litres</b> ≈ <b>£"+(l*+$("fp").value).toFixed(2)+"</b>";}
["fm","fmpg","fp"].forEach(id=>$(id).oninput=fuel);fuel();
function earn(){$("oj").textContent=$("ojr").value;const w=+$("ojr").value*+$("op").value*0.75;
 $("oout").innerHTML="You keep <b class='big'>£"+w.toFixed(0)+"/week</b><br>≈ £"+(w*52).toLocaleString()+"/year at that rate, before your costs.";}
$("ojr").oninput=earn;$("op").oninput=earn;earn();
// ---- live map + operator location sharing ----
let liveMap=null,liveMarkers=[],mapTimer=null;
async function refreshLive(){
 try{const r=await fetch("/api/v1/operators-live");const d=await r.json();
  liveMarkers.forEach(m=>m.remove());liveMarkers=[];
  (d.operators||[]).forEach(o=>{
   const mk=L.marker([o.approx_lat,o.approx_lng],{icon:L.divIcon({className:"",
    html:"<div style='width:22px;height:22px;border-radius:50%;background:#e8590c;border:3px solid #fff;box-shadow:0 0 0 8px rgba(232,89,12,.35)'></div>",
    iconSize:[22,22]})}).addTo(liveMap)
    .bindPopup("Operator available — "+o.area+" (approximate area)");
   liveMarkers.push(mk);});
  $("mapout").innerHTML=d.count
   ?"<b>"+d.count+" operator(s) live now</b> — "+Object.entries(d.by_area).map(([a,n])=>n+" in "+a).join(", ")+". Request a rescue and dispatch assigns the nearest approved operator."
   :"<b>Operators joining across the UK — nationwide coverage building.</b> Nobody is sharing a live location right now. That does not mean no help: requests are accepted UK-wide, and dispatch will confirm honestly whether an approved operator can cover you.";
 }catch(e){$("mapout").textContent="Live map unavailable right now — request a rescue and dispatch confirms.";}}
function initLiveMap(){
 if(liveMap){liveMap.invalidateSize();refreshLive();return;}
 liveMap=L.map("livemap").setView([54.5,-3.5],6);
 L.tileLayer("https://tile.openstreetmap.org/{z}/{x}/{y}.png",{maxZoom:19,attribution:"&copy; OpenStreetMap contributors"}).addTo(liveMap);
 refreshLive();mapTimer=setInterval(refreshLive,30000);}
document.querySelectorAll("nav.tabs button").forEach(b=>b.addEventListener("click",()=>{
 if(b.dataset.t==="map")setTimeout(initLiveMap,60);}));
$("myloc").onclick=()=>{navigator.geolocation.getCurrentPosition(p=>{
 if(!liveMap)initLiveMap();
 const pos=[p.coords.latitude,p.coords.longitude];
 L.circleMarker(pos,{radius:9,color:"#fff",weight:3,fillColor:"#137333",fillOpacity:1}).addTo(liveMap).bindPopup("You are here").openPopup();
 liveMap.setView(pos,13);},
 e=>{$("mapout").textContent="Location permission denied — map still shows live operators.";});};
let sharing=false,shareTimer=null,shareWatch=null,lastFix=null;
async function sendFix(){
 const ref=$("opref").value.trim().toUpperCase();
 if(!ref||!lastFix)return;
 await fetch("/api/v1/operator-location",{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify({operator_reference:ref,lat:lastFix.lat,lng:lastFix.lng,
   heading:lastFix.heading,speed_mph:lastFix.speed,sharing:true})}).catch(()=>{});}
$("sharebtn").onclick=()=>{
 const out=$("shareout");out.style.display="block";
 if(!sharing){
  const ref=$("opref").value.trim().toUpperCase();
  if(!/^RN-[A-Z0-9]{4,12}$/.test(ref)){out.textContent="Enter your operator reference first (e.g. RN-ABC123).";return;}
  sharing=true;$("sharebtn").textContent="Stop sharing";
  out.textContent="Sharing on — waiting for GPS fix…";
  shareWatch=navigator.geolocation.watchPosition(p=>{
   lastFix={lat:p.coords.latitude,lng:p.coords.longitude,heading:p.coords.heading,
    speed:p.coords.speed!=null?Math.round(p.coords.speed*2.237):null};
   out.innerHTML="<b style='color:var(--ok)'>Live.</b> Dispatch sees your exact position; customers see only an approximate area. Sending every 20 seconds.";
   sendFix();},
   e=>{out.textContent="Location permission needed to share ("+e.message+").";},
   {enableHighAccuracy:true,maximumAge:5000});
  shareTimer=setInterval(sendFix,20000);
 }else{
  sharing=false;$("sharebtn").textContent="Start sharing";
  if(shareWatch!=null)navigator.geolocation.clearWatch(shareWatch);
  clearInterval(shareTimer);
  const ref=$("opref").value.trim().toUpperCase();
  fetch("/api/v1/operator-location",{method:"POST",headers:{"Content-Type":"application/json"},
   body:JSON.stringify({operator_reference:ref,sharing:false})}).catch(()=>{});
  out.textContent="Sharing off — you are off the live map.";}};

</script></body></html>
"""


# --------------------------------------------------------------------------
# Live operator locations (opt-in) + driver navigation
# Privacy: public feed is snapped to a ~1km grid with no name/phone/plate.
# Exact positions are dispatch-only (API key). In-memory with 10-min TTL:
# a restart simply clears the map until operators share again.
# --------------------------------------------------------------------------
import re as _re
import threading as _threading

LOCATION_TTL_SECONDS = 600
_operator_locations: dict[str, dict[str, Any]] = {}
_location_lock = _threading.Lock()
_OPERATOR_REF_RE = _re.compile(r"^RN-[A-Za-z0-9]{4,12}$")


def _approx_coord(value: float, step: float) -> float:
    """Snap to centre of a ~1km grid cell (lat step .01, lng step .015 at UK lat)."""
    return round(math.floor(value / step) * step + step / 2, 5)


def _area_label(lat: float, lng: float) -> str:
    towns = [("Slough", 51.510, -0.595), ("Windsor", 51.483, -0.604),
             ("Maidenhead", 51.522, -0.719), ("Reading", 51.454, -0.978),
             ("London", 51.507, -0.128), ("Manchester", 53.481, -2.243),
             ("Birmingham", 52.486, -1.890), ("Leeds", 53.801, -1.549),
             ("Liverpool", 53.408, -2.992), ("Sheffield", 53.381, -1.470),
             ("Bristol", 51.454, -2.588), ("Newcastle", 54.978, -1.617),
             ("Nottingham", 52.954, -1.158), ("Southampton", 50.905, -1.404),
             ("Exeter", 50.718, -3.534), ("Edinburgh", 55.953, -3.188),
             ("Glasgow", 55.864, -4.252), ("Aberdeen", 57.149, -2.094),
             ("Inverness", 57.478, -4.224), ("Cardiff", 51.481, -3.179),
             ("Swansea", 51.621, -3.943), ("Belfast", 54.597, -5.930),
             ("Derry", 54.997, -7.309)]
    best, best_d = None, 1e9
    for name, tlat, tlng in towns:
        d = haversine_miles(lat, lng, tlat, tlng)
        if float(d) < best_d:
            best, best_d = name, float(d)
    if best and best_d <= 12:
        return best + " area"
    if lng < -5.4 and lat > 54.0:
        return "Northern Ireland"
    if lat >= 55.0:
        return "Scotland"
    if lng < -2.7 and 51.3 < lat < 53.4:
        return "Wales"
    return "England"


def _prune_locations(now: Optional[float] = None) -> None:
    now = now if now is not None else _time.time()
    stale = [k for k, v in _operator_locations.items()
             if now - v["updated_at_epoch"] > LOCATION_TTL_SECONDS]
    for k in stale:
        _operator_locations.pop(k, None)


class OperatorLocationIn(BaseModel):
    operator_reference: str = Field(min_length=4, max_length=20)
    lat: Optional[float] = Field(default=None, ge=-90, le=90)
    lng: Optional[float] = Field(default=None, ge=-180, le=180)
    heading: Optional[float] = Field(default=None, ge=0, lt=360)
    speed_mph: Optional[float] = Field(default=None, ge=0, le=200)
    status: str = Field(default="available", max_length=20)
    sharing: bool = True


class OfferRespondIn(BaseModel):
    """Operator response to a dispatch offer (reference + phone identity,
    or a driver session cookie)."""
    operator_reference: str = ""
    phone: str = ""
    accept: bool


class ChatIn(BaseModel):
    message: str = Field(min_length=1, max_length=2000)


NAVIGATE_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — driver navigation</title>
__RN_ICON_LINKS__
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css">
<style>
:root{--ink:#101c2a;--accent:#e8590c;--line:#d8dee6;--mut:#5a6a7a;--ok:#137333;--bad:#b3261e}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--ink);background:#f4f6f9}
header{background:#101c2a;color:#fff;padding:16px}.wrap{max-width:820px;margin:0 auto}
.brand{font-weight:800;letter-spacing:.08em}.brand span{color:#ffb37a}
h1{font-size:24px;margin:8px 0 4px}.sub{color:#c7d2df;font-size:14px;line-height:1.5;margin:0}
main{padding:14px 14px 40px}.card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:16px;margin-bottom:12px}
label{display:block;font-size:13.5px;font-weight:600;margin:10px 0 4px}
input{width:100%;padding:12px;border:1px solid var(--line);border-radius:9px;font-size:16px}
button.act{width:100%;padding:14px;margin-top:12px;border:0;border-radius:10px;background:var(--accent);color:#fff;font-size:16px;font-weight:700;cursor:pointer}
button.alt{background:var(--ink)}
#map{height:46vh;min-height:300px;border-radius:12px;border:1px solid var(--line);z-index:0}
.dash{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-top:12px}
.dash div{background:#101c2a;color:#fff;border-radius:12px;padding:10px;text-align:center}
.dash b{display:block;font-size:24px}.dash span{font-size:11px;color:#c7d2df}
.dash .over b{color:#ff8a80}
.alert{display:none;border-radius:10px;padding:12px 14px;margin-top:12px;font-size:15px;line-height:1.5}
.alert.warn{display:block;background:#fff4ec;border:1px solid #f3c9a8;color:#5c3a1e}
.alert.bad{display:block;background:#fdecea;border:1px solid #f2b8b5;color:#7a1a15}
ol.turns{margin:8px 0;padding-left:22px;line-height:1.7;font-size:15px}
.small{font-size:12.5px;color:var(--mut);line-height:1.55}
@media(max-width:560px){.dash{grid-template-columns:1fr 1fr}}
</style></head><body>
<header><div class="wrap"><div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE <span>NOW</span></span></div>
<h1>Driver navigation</h1>
<p class="sub">Free routing (OSRM + OpenStreetMap). Live GPS speed, ETA, distance left, speed-limit and camera alerts where OpenStreetMap has the data. <b>Always obey the actual signs and limits on the road</b> — map data can be incomplete or out of date, and you are responsible for your driving.</p>
</div></header>
<main><div class="wrap">
<div class="card">
<label for="dest">Destination — postcode, address, or lat,lng</label>
<input id="dest" placeholder="e.g. SL2 5HG or 51.5105,-0.5950" autocomplete="off">
<button class="act" id="go">Navigate</button>
<button class="act alt" id="recalc" style="display:none">Recalculate route from my position</button>
<div class="alert" id="alert"></div>
<div class="dash">
<div id="d-speed"><b id="speed">–</b><span>mph (GPS)</span></div>
<div id="d-limit"><b id="limit">?</b><span>speed limit (OSM)</span></div>
<div><b id="eta">–</b><span>ETA remaining</span></div>
<div><b id="dist">–</b><span>miles remaining</span></div>
</div>
<p class="small" id="status">Tap Navigate — we&rsquo;ll ask for your location, find the destination, and plot the route. Speed cameras on the route (from OpenStreetMap) are marked 📷 with a warning as you approach.</p>
</div>
<div class="card"><div id="map"></div>
<p class="small">Map © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap contributors</a> · Routing by <a href="https://project-osrm.org">OSRM</a> · Geocoding by Nominatim · Speed limits &amp; cameras from OpenStreetMap via Overpass — coverage varies and may be outdated. Never use this while driving unsafely; set it up before you move.</p></div>
<div class="card"><h2 style="margin:0 0 6px;font-size:17px">Turns</h2><ol class="turns" id="turns"><li>Route turns will appear here.</li></ol></div>
</div></main>
<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<script>
const $=id=>document.getElementById(id);
const map=L.map("map").setView([51.5105,-0.5950],12);
L.tileLayer("https://tile.openstreetmap.org/{z}/{x}/{y}.png",{maxZoom:19,attribution:"&copy; OpenStreetMap contributors"}).addTo(map);
let me=null,meMarker=null,destLatLng=null,routeLine=null,routeCoords=[],cum=[],totalDist=0,totalDur=0,cameras=[],camMarkers=[],alerted=new Set(),lastPos=null,lastLimitCheck=0,limitMph=null,watchId=null;
function hav(a,b){const R=3958.8,dLa=(b[0]-a[0])*Math.PI/180,dLo=(b[1]-a[1])*Math.PI/180;
 const h=Math.sin(dLa/2)**2+Math.cos(a[0]*Math.PI/180)*Math.cos(b[0]*Math.PI/180)*Math.sin(dLo/2)**2;
 return 2*R*Math.asin(Math.sqrt(h));}
function fmtEta(s){if(!isFinite(s))return "–";const m=Math.round(s/60);
 const arr=new Date(Date.now()+s*1000).toLocaleTimeString("en-GB",{hour:"2-digit",minute:"2-digit"});
 return m<60?m+" min ("+arr+")":Math.floor(m/60)+"h "+(m%60)+"m ("+arr+")";}
function showAlert(msg,cls){const a=$("alert");a.textContent=msg;a.className="alert "+(cls||"warn");}
async function geocode(q){
 const m=q.match(/^(-?\\d+\\.\\d+)\\s*,\\s*(-?\\d+\\.\\d+)$/);
 if(m)return{lat:+m[1],lng:+m[2],label:q};
 const r=await fetch("https://nominatim.openstreetmap.org/search?format=jsonv2&limit=1&countrycodes=gb&q="+encodeURIComponent(q),
  {headers:{"Accept":"application/json"}});
 const d=await r.json();
 if(!d.length)throw new Error("Destination not found — check the postcode/address.");
 return{lat:+d[0].lat,lng:+d[0].lon,label:d[0].display_name};}
async function route(){
 if(!me||!destLatLng)return;
 const url="https://router.project-osrm.org/route/v1/driving/"+me[1]+","+me[0]+";"+destLatLng[1]+","+destLatLng[0]
  +"?overview=full&geometries=geojson&steps=true";
 const r=await fetch(url);const d=await r.json();
 if(d.code!=="Ok"||!d.routes.length)throw new Error("No driving route found.");
 const rt=d.routes[0];totalDist=rt.distance/1609.34;totalDur=rt.duration;
 routeCoords=rt.geometry.coordinates.map(c=>[c[1],c[0]]);
 cum=[0];for(let i=1;i<routeCoords.length;i++)cum.push(cum[i-1]+hav(routeCoords[i-1],routeCoords[i]));
 if(routeLine)routeLine.remove();
 routeLine=L.polyline(routeCoords,{color:"#e8590c",weight:5}).addTo(map);
 map.fitBounds(routeLine.getBounds(),{padding:[30,30]});
 const turns=[];
 rt.legs.forEach(leg=>leg.steps.forEach(st=>{
  const man=st.maneuver||{};let t=(man.type||"")+(man.modifier?" "+man.modifier:"");
  if(st.name)t+=" onto "+st.name;
  turns.push(t.charAt(0).toUpperCase()+t.slice(1)+" — "+(st.distance/1609.34).toFixed(1)+" mi");}));
 $("turns").innerHTML=turns.map(t=>"<li>"+t+"</li>").join("");
 $("status").textContent="Route: "+totalDist.toFixed(1)+" miles, about "+fmtEta(totalDur)+". Cameras loading…";
 loadCameras();updateProgress();}
async function loadCameras(){
 camMarkers.forEach(m=>m.remove());camMarkers=[];cameras=[];alerted.clear();
 if(!routeCoords.length)return;
 const lats=routeCoords.map(c=>c[0]),lngs=routeCoords.map(c=>c[1]);
 const bbox=[Math.min(...lats)-0.01,Math.min(...lngs)-0.015,Math.max(...lats)+0.01,Math.max(...lngs)+0.015].join(",");
 const q="[out:json][timeout:25];node[\"highway\"=\"speed_camera\"]("+bbox+");out body;";
 try{const r=await fetch("https://overpass-api.de/api/interpreter",{method:"POST",body:"data="+encodeURIComponent(q)});
  const d=await r.json();
  cameras=(d.elements||[]).map(e=>({id:e.id,lat:e.lat,lng:e.lon,maxspeed:(e.tags||{}).maxspeed||null}));
  cameras.forEach(c=>{const mk=L.marker([c.lat,c.lng],{icon:L.divIcon({className:"",html:"<div style='font-size:20px'>📷</div>",iconSize:[24,24]})})
   .addTo(map).bindPopup("Speed camera (OpenStreetMap)"+(c.maxspeed?" — limit "+c.maxspeed:"")+". Data may be incomplete/outdated.");
   camMarkers.push(mk);});
  $("status").textContent="Route: "+totalDist.toFixed(1)+" miles, about "+fmtEta(totalDur)+". "+cameras.length+" camera(s) marked from OpenStreetMap (may be incomplete).";
 }catch(e){$("status").textContent="Route ready. Camera data unavailable right now — obey signs and limits.";}}
async function checkLimit(){
 if(!me||Date.now()-lastLimitCheck<15000)return;lastLimitCheck=Date.now();
 const q="[out:json][timeout:15];way(around:35,"+me[0]+","+me[1]+")[\"highway\"][\"maxspeed\"];out tags 5;";
 try{const r=await fetch("https://overpass-api.de/api/interpreter",{method:"POST",body:"data="+encodeURIComponent(q)});
  const d=await r.json();const el=(d.elements||[])[0];
  if(!el){limitMph=null;$("limit").textContent="?";return;}
  const raw=String(el.tags.maxspeed).trim().toLowerCase();
  if(raw.includes("national")){limitMph=null;$("limit").textContent="NSL";}
  else{const n=parseFloat(raw);limitMph=raw.includes("km")?Math.round(n*0.621):n;$("limit").textContent=limitMph;}
 }catch(e){limitMph=null;$("limit").textContent="?";}}
function updateProgress(){
 if(!me||!routeCoords.length)return;
 let bi=0,bd=1e9;
 routeCoords.forEach((c,i)=>{const d=hav(me,c);if(d<bd){bd=d;bi=i;}});
 const remaining=Math.max(0,totalDist-cum[bi]);
 $("dist").textContent=remaining.toFixed(1);
 $("eta").textContent=fmtEta(totalDist?totalDur*remaining/totalDist:0);
 if(bd>0.1){showAlert("You look off-route ("+bd.toFixed(1)+" mi from the line). Tap Recalculate when safe.","warn");
  $("recalc").style.display="block";}
 else{$("recalc").style.display="none";if($("alert").className.includes("warn"))$("alert").className="alert";}
 cameras.forEach(c=>{const d=hav(me,[c.lat,c.lng]);
  if(d<0.3&&!alerted.has(c.id)){alerted.add(c.id);
   showAlert("📷 Speed camera ahead within "+Math.round(d*1760)+" yards (OpenStreetMap data — may be incomplete). Check your speed and the signs.","warn");}});}
function onPos(p){
 const now=Date.now();const pos=[p.coords.latitude,p.coords.longitude];
 let mph=null;
 if(p.coords.speed!=null&&p.coords.speed>=0)mph=p.coords.speed*2.237;
 else if(lastPos){const dt=(now-lastPos.t)/3600000;if(dt>0)mph=hav(lastPos.pos,pos)/dt;}
 lastPos={pos:pos,t:now};me=pos;
 if(!meMarker)meMarker=L.circleMarker(pos,{radius:9,color:"#fff",weight:3,fillColor:"#e8590c",fillOpacity:1}).addTo(map);
 else meMarker.setLatLng(pos);
 $("speed").textContent=mph==null?"–":Math.round(mph);
 const over=limitMph&&mph!=null&&mph>limitMph+2;
 $("d-speed").className=over?"over":"";
 if(over)showAlert("⚠️ "+Math.round(mph)+" mph in a "+limitMph+" mph limit (OpenStreetMap). Slow down — the signs on the road are what count.","bad");
 checkLimit();updateProgress();}
$("go").onclick=async()=>{
 const q=$("dest").value.trim();if(!q){showAlert("Enter a destination postcode or address.","warn");return;}
 $("status").textContent="Finding destination and your position…";
 try{const g=await geocode(q);destLatLng=[g.lat,g.lng];
  L.marker(destLatLng).addTo(map).bindPopup(g.label).openPopup();
  if(watchId!=null)navigator.geolocation.clearWatch(watchId);
  watchId=navigator.geolocation.watchPosition(async p=>{const first=!me;onPos(p);
    if(first){try{await route();}catch(e){showAlert(e.message,"warn");}}},
   e=>showAlert("Location permission needed for navigation ("+e.message+").","bad"),
   {enableHighAccuracy:true,maximumAge:2000,timeout:15000});
 }catch(e){showAlert(e.message,"warn");}};
$("recalc").onclick=async()=>{try{await route();showAlert("Route recalculated.","warn");}catch(e){showAlert(e.message,"warn");}};
// Job deep-link: /navigate?to=<postcode|address|lat,lng>&label=<job leg> auto-starts navigation.
(function(){const p=new URLSearchParams(location.search);const to=p.get("to");const label=p.get("label");
 if(to){$("dest").value=to;
  if(label)$("status").textContent="Job navigation: "+label+" \u2014 starting\u2026 allow location access.";
  $("go").click();}})();
</script></body></html>
"""

CONTRACT_VERSION = "2026-12-15 v1"


def contract_html(job: Optional[dict[str, Any]] = None) -> str:
    """Client-Operator Recovery Contract. Public template when
    job is None; filled, printable copy (with e-signature status) per job."""
    j = job or {}
    def v(key: str, blank: str = "— to be completed on booking —") -> str:
        val = j.get(key)
        return _html.escape(str(val)) if val not in (None, "") else blank
    client_sig = j.get("client_acceptance") or {}
    op_sig = j.get("operator_acceptance") or {}
    def sig_line(label: str, sig: dict[str, Any]) -> str:
        if sig.get("signature_name"):
            return (f"<p><b>{label} e-signed:</b> {_html.escape(str(sig['signature_name']))} "
                    f"at {_html.escape(str(sig.get('accepted_at') or ''))} (electronic signature — typed name, "
                    f"acceptance recorded with timestamp, IP and device details).</p>")
        return f"<p><b>{label}:</b> not yet e-signed.</p>"
    tariff = v("request_type", "emergency / planned")
    return f"""<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — Client–Operator Recovery Contract</title>
{ICON_LINKS}
<style>
:root{{--ink:#14202e;--mut:#5a6b7c;--line:#dbe3ec;--amber:#f5a623;--navy:#0f2a44}}
*{{box-sizing:border-box}}body{{margin:0;font-family:-apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif;color:var(--ink);background:#f6f8fb}}
.wrap{{max-width:760px;margin:0 auto;padding:0 16px}}
header{{background:var(--navy);color:#fff;padding:26px 0 20px}}
.brand{{font-weight:800;letter-spacing:.14em;font-size:13px;color:var(--amber)}}
h1{{font-size:27px;margin:8px 0 6px;line-height:1.15}}.sub{{color:#c7d5e4;line-height:1.5;margin:0}}
main{{padding:18px 0 44px}}.card{{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px 20px}}
h2{{font-size:17px;margin:22px 0 6px}}h2:first-child{{margin-top:0}}
p,li,td{{line-height:1.6;font-size:15px}}ul{{padding-left:20px;margin:6px 0}}
table{{width:100%;border-collapse:collapse;margin:8px 0}}td{{border:1px solid var(--line);padding:8px 10px;vertical-align:top}}
td:first-child{{font-weight:700;width:38%;background:#f6f8fb}}
.key{{background:#fff7e0;border:1px solid #f0d48a;border-radius:10px;padding:12px 14px}}
a{{color:#0b5cad}}.small{{font-size:12.5px;color:var(--mut);line-height:1.5}}
.print{{display:inline-block;margin:14px 0;padding:12px 18px;background:var(--navy);color:#fff;border-radius:10px;font-weight:700;text-decoration:none}}
@media print{{body{{background:#fff}}header{{background:#fff;color:#000}}.sub{{color:#333}}.card{{border:0}}.print{{display:none}}}}
</style></head><body>
<header><div class="wrap"><div style="display:flex;align-items:center;gap:10px">{LOGO_SVG}<span class="brand">RESCUE NOW</span></div>
<h1>Client–Operator Recovery Contract</h1>
<p class="sub">This contract is between the client and the independent operator. Rescue Now only provides the booking technology — it is not a party to this contract.</p>
</div></header>
<main><div class="wrap"><div class="card">

<h2>1. The parties</h2>
<p class="key"><b>Client:</b> {v("client_name", "the customer named on the booking")}<br>
<b>Operator:</b> {v("operator_name", "the independent recovery operator who accepts and attends the job")} {v("operator_reference", "")}<br>
<b>Rescue Now</b> provides booking, pricing and dispatch-record technology only. Rescue Now is <b>not</b> a party to this contract, is not the operator&rsquo;s employer, agent or partner, does not own the recovery vehicle, and is not breakdown-cover insurance.</p>

<h2>2. The job</h2>
<table>
<tr><td>Job reference</td><td>{v("reference")}</td></tr>
<tr><td>Tariff</td><td>{tariff} (emergency: £75 base / £90 minimum, +25% out of hours · planned: £55 base / £65 minimum, +15% out of hours; first 5 miles included, then per mile by vehicle type)</td></tr>
<tr><td>Vehicle</td><td>{v("vehicle_class")} · registration {v("vehicle_registration")}</td></tr>
<tr><td>Pickup</td><td>{v("pickup_location")} {v("pickup_postcode", "")}</td></tr>
<tr><td>Drop-off</td><td>{v("dropoff_location")} {v("dropoff_postcode", "")}</td></tr>
<tr><td>Distance / price</td><td>{v("distance_miles")} miles · fixed price {v("price_gbp", "as quoted and confirmed before dispatch")}</td></tr>
<tr><td>Photo description</td><td>{v("issue_description", "the client&rsquo;s mandatory vehicle photo and edited AI description on the booking record")}</td></tr>
</table>
<p>The fixed price is based on the client&rsquo;s photo and description. The fixed price may include an adverse-weather uplift of up to 15% during Met Office weather warnings affecting the pickup area; where it applies it is shown itemised in the quote before booking and forms part of the price the client accepts. Of every charge, 75% is the operator&rsquo;s fee and 25% is Rescue Now&rsquo;s platform commission — that split is a separate arrangement between the operator and the platform and does not make Rescue Now a party to this contract or liable for the job.</p>

<h2>3. The operator agrees to</h2>
<ul>
<li>Hold the correct driving licence for the recovery vehicle and any trailer, and valid motor insurance covering hire-and-reward recovery work for this job.</li>
<li>Use a roadworthy, taxed vehicle with valid MOT/annual test where required, and hold an operator licence where the law requires one for the work accepted (planned moves of non-broken-down vehicles over 3,500kg can require one).</li>
<li>Load, secure, transport and unload the client&rsquo;s vehicle with reasonable care and skill, obey traffic law, and only accept work they are licensed, insured and equipped to do safely.</li>
<li>Be solely responsible for damage, injury or loss caused by their work or driving — claims are made against the operator and their insurer.</li>
<li>Pay their own taxes (income tax, National Insurance, VAT where applicable) on their 75%. They are an independent business, not an employee or worker of the client or of Rescue Now.</li>
</ul>

<h2>4. The client agrees to</h2>
<ul>
<li>Give an accurate photo and description of the vehicle, condition, location and access, and correct anything the AI description got wrong before booking.</li>
<li>Have the right to move the vehicle (owner, or authorised by the owner), provide keys/access as stated, be reachable, and remove valuables and personal items (neither party is responsible for items left in the vehicle unless the operator agrees otherwise in writing).</li>
<li>Pay the fixed price, plus any charge that properly applies under clause 5.</li>
<li>Pay any taxes or charges that are legally theirs.</li>
</ul>

<h2>5. Cancellation, attendance, waiting, misdescription</h2>
<ul>
<li><b>Cancellation</b> once the operator is en route to pickup: £25 emergency / £20 planned.</li>
<li><b>Attendance / misdescription:</b> if the vehicle or access differs materially from the photo/description and the job cannot proceed as booked, £90 emergency / £65 planned; if it can proceed at a different price, the operator re-quotes and the client may accept or cancel under this clause.</li>
<li><b>Waiting</b> beyond 15 minutes at pickup or drop-off caused by the client: £10 per 10 minutes.</li>
<li>Charges under this clause are split 75% operator / 25% platform like every charge.</li>
</ul>

<h2>6. Damage and disputes — directly between client and operator</h2>
<p>Any damage, delay, quality issue or dispute about the job is between the client and the operator directly (and the operator&rsquo;s insurer). Rescue Now is not liable for it and does not decide it; as a courtesy it may pass messages and share the booking record, photos, agreed price and acceptance records, without becoming a party.</p>

<h2>7. Liability</h2>
<p>Each party is liable for loss they cause, subject to this clause. To the maximum extent permitted by law, neither party is liable to the other for indirect or consequential loss (such as loss of use, hire costs or missed appointments), and the operator&rsquo;s total liability under this contract is capped at the job price paid, except where the law does not allow a cap. Nothing in this contract excludes or limits liability that cannot legally be excluded — including death or personal injury caused by negligence, fraud or fraudulent misrepresentation, or the client&rsquo;s statutory consumer rights. Rescue Now has no liability under this contract, as it is not a party; its separate platform terms apply to use of the booking technology.</p>

<h2>8. General</h2>
<p>This contract is governed by the law of England and Wales; where the job takes place in Scotland or Northern Ireland, the client&rsquo;s mandatory consumer rights under the law there are preserved. If any part is unenforceable, the rest still applies. Changes must be agreed by both parties (a re-quote accepted by the client counts). Contract version: {CONTRACT_VERSION}.</p>

<h2>9. Electronic signatures — how acceptance works</h2>
<p>The client e-signs by ticking the contract box and typing their full name when requesting the job. The operator e-signs this standing contract at sign-up and e-signs again for each job when accepting dispatch. Typing your name with the acceptance box ticked is your electronic signature and binds you to this contract; each acceptance is recorded with the name, date/time, IP address and device details.</p>
{sig_line("Client", client_sig)}
{sig_line("Operator", op_sig)}
<a class="print" href="#" onclick="window.print();return false">Print / save as PDF</a>
<p class="small">Rescue Now · booking technology only · <a href="/">Home</a> · <a href="/request-rescue">Request rescue</a> · <a href="/operator-signup">Drive with us</a> · <a href="/contract/accept">Operator: accept a job contract</a> · <a href="/terms">Platform terms</a><br>Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</div></div></main></body></html>
"""


CONTRACT_ACCEPT_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — Operator: accept job contract</title>
__RN_ICON_LINKS__
<style>
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif;color:#14202e;background:#f6f8fb}
.wrap{max-width:560px;margin:0 auto;padding:20px 16px 44px}
.card{background:#fff;border:1px solid #dbe3ec;border-radius:14px;padding:20px}
label{display:block;font-weight:700;margin:14px 0 5px}input{width:100%;padding:13px;border:1px solid #c4d0de;border-radius:10px;font-size:16px}
.go{width:100%;padding:15px;margin-top:18px;border:0;border-radius:11px;background:#0f2a44;color:#fff;font-size:17px;font-weight:800;cursor:pointer}
.err{display:none;background:#fdecec;border:1px solid #f3b3b3;border-radius:10px;padding:12px;margin-top:14px}
.ok{display:none;background:#e8f7ee;border:1px solid #a8dcbc;border-radius:10px;padding:14px;margin-top:14px}
.small{font-size:13px;color:#5a6b7c;line-height:1.5}a{color:#0b5cad}
</style></head><body><div class="wrap"><div class="card">
<div style="display:flex;align-items:center;gap:10px;margin-bottom:12px">__RN_LOGO__<span style="font-weight:800;letter-spacing:.14em;font-size:13px;color:#0f2a44">RESCUE NOW</span></div>
<h1 style="font-size:24px;margin:0 0 6px">Accept this job&rsquo;s contract</h1>
<p class="small">Operators: e-sign the <a href="/contract" target="_blank">Client–Operator Recovery Contract</a> for the job dispatch gave you. The contract is between you and the client; Rescue Now is booking technology only.</p>
<label>Job reference (e.g. RNJ-ABC123)</label><input id="jobref" placeholder="RNJ-XXXXXX">
<label>Contract token (from dispatch link, if given)</label><input id="token" placeholder="optional if dispatch sent a link">
<label>Your operator reference</label><input id="opref" placeholder="RN-XXXXXX">
<label>Your mobile number</label><input id="phone" type="tel" placeholder="07…">
<label style="font-weight:400"><input type="checkbox" id="accepted" style="width:auto"> I accept and e-sign the Client–Operator Recovery Contract for this job. *</label>
<label>Type your full name to sign *</label><input id="sig" placeholder="Your full name = your electronic signature">
<button class="go" id="go">E-sign &amp; accept job contract</button>
<div class="err" id="err"></div><div class="ok" id="ok"></div>
</div></div>
<script>
const q=new URLSearchParams(location.search);
if(q.get("job"))document.getElementById("jobref").value=q.get("job");
if(q.get("token"))document.getElementById("token").value=q.get("token");
document.getElementById("go").onclick=async()=>{
 const err=document.getElementById("err"),ok=document.getElementById("ok");
 err.style.display="none";ok.style.display="none";
 const body={job_reference:document.getElementById("jobref").value.trim(),token:document.getElementById("token").value.trim()||null,
 operator_reference:document.getElementById("opref").value.trim(),phone:document.getElementById("phone").value.trim(),
 signature_name:document.getElementById("sig").value.trim(),accepted:document.getElementById("accepted").checked};
 const r=await fetch("/api/v1/contract-accept",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)});
 const d=await r.json().catch(()=>({}));
 if(!r.ok){err.textContent=(typeof d.detail==="string"?d.detail:"Could not record acceptance — check the details.");err.style.display="block";return;}
 ok.innerHTML="<b>Contract e-signed ✓</b><br>"+d.message+(d.contract_url?'<br><a href="'+d.contract_url+'" target="_blank" style="font-weight:700">View / print the signed contract →</a>':"");
 ok.style.display="block";};
</script></body></html>
"""


TERMS_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — Terms: who is responsible for what</title>
__RN_ICON_LINKS__
<style>
:root{--ink:#14202e;--mut:#5a6b7c;--line:#dbe3ec;--amber:#f5a623;--navy:#0f2a44}
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif;color:var(--ink);background:#f6f8fb}
.wrap{max-width:760px;margin:0 auto;padding:0 16px}
header{background:var(--navy);color:#fff;padding:26px 0 20px}
.brand{font-weight:800;letter-spacing:.14em;font-size:13px;color:var(--amber)}
h1{font-size:28px;margin:8px 0 6px;line-height:1.15}.sub{color:#c7d5e4;line-height:1.5;margin:0}
main{padding:18px 0 44px}.card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px 20px}
h2{font-size:17px;margin:22px 0 6px}h2:first-child{margin-top:0}
p,li{line-height:1.6;font-size:15px}ul{padding-left:20px;margin:6px 0}
.key{background:#fff7e0;border:1px solid #f0d48a;border-radius:10px;padding:12px 14px}
a{color:#0b5cad}.small{font-size:12.5px;color:var(--mut);line-height:1.5}
</style></head><body>
<header><div class="wrap"><div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE NOW</span></div>
<h1>Terms — who is responsible for what</h1>
<p class="sub">Rescue Now is the booking technology. The recovery itself is between you and the independent operator.</p>
</div></header>
<main><div class="wrap"><div class="card">

<h2>1. What Rescue Now is — and is not</h2>
<p class="key"><b>Rescue Now is a booking, introduction and dispatch platform only.</b> We provide the technology that takes your request, prices it from our published tariffs, and introduces you to an independent recovery operator. We do not own recovery trucks, we do not employ the operators, we are not a recovery operator, and we are not breakdown-cover insurance.</p>
<p>The contract for the recovery work itself is made <b>directly between the customer and the operator who attends</b>. Rescue Now is not a party to that contract.</p>

<h2>2. The operator is responsible for the job</h2>
<p>Each operator is an independent business (sole trader or company), not our employee, worker, agent or partner. The operator alone is responsible for:</p>
<ul>
<li>the recovery work, driving, loading, securing, transport and unloading;</li>
<li>any damage to your vehicle, other property, or injury caused by their work or driving — claims go to the operator and their insurer;</li>
<li>their own motor insurance (including hire-and-reward cover), driving licence, vehicle roadworthiness, MOT, tax and any operator licence their work needs;</li>
<li>their conduct, timescales, equipment and compliance with the law;</li>
<li><b>their own taxes</b> — income tax, National Insurance, VAT and any other tax or levy on what they earn. Operators are paid 75% of each charge; the remaining 25% is our platform fee. Nothing we pay an operator is wages, and we do not deduct or account for their tax.</li>
</ul>

<h2>3. The customer is responsible for their side</h2>
<ul>
<li>Giving an accurate description and photo of the vehicle, its condition, location and access. If the vehicle differs materially on arrival, the operator may re-quote, and the attendance fee applies if the job cannot proceed (£90 emergency / £65 planned).</li>
<li>Having the right to move the vehicle (you own it or the owner has authorised you), having keys available where stated, and being reachable and present where required.</li>
<li>Paying the agreed price and any cancellation fee once the operator is en route (£25 emergency / £20 planned).</li>
<li>Any taxes, charges or fees that are yours by law (for example charges at the destination, or tax on any amount you reclaim).</li>
<li>Removing valuables and personal items; neither the operator nor Rescue Now is responsible for items left in the vehicle unless the operator agrees otherwise in writing.</li>
</ul>

<h2>4. Prices and the 75/25 split</h2>
<p>Published tariffs, first 5 miles included: <b>emergency £75 base, £90 minimum</b> fare, +25% out of hours; <b>planned movement £55 base, £65 minimum</b> fare, +15% out of hours; then per mile by vehicle type, with a cheaper long rate after 30 miles. Every charge — job price, cancellation and attendance fees — is split <b>75% to the operator, 25% platform fee</b>. The platform never subsidises a job, and no operator is guaranteed any volume of work.</p>
<p>Prices may include an adverse-weather uplift of up to 15% during Met Office weather warnings affecting the pickup area; it is always shown itemised in the quote before booking and forms part of the price the customer accepts. Combined with any out-of-hours uplift, the total uplift never exceeds 25% of the pre-uplift price. Cancellation and attendance fees never carry the uplift.</p>

<h2>5. Damage, disputes and conflicts — between customer and operator</h2>
<p>Any dispute or conflict about the recovery — damage, delay, quality, conduct, or anything that happened during the job — is <b>between the customer and the operator directly</b>. Rescue Now is not liable for it and does not decide it. As a courtesy we may pass messages and share the booking record, agreed price and photos we hold, but doing so does not make us a party to the dispute or liable for its outcome.</p>

<h2>6. Our liability — kept to the lawful minimum</h2>
<p>To the maximum extent permitted by law, Rescue Now is not liable for: damage to any vehicle or property; delay or failure to attend; loss of use, hire costs, missed appointments or any indirect or consequential loss; the acts or omissions of any operator or customer; or any tax, fine, penalty or expense that belongs to the operator or the customer. Where we are liable despite this clause, our total liability is limited to the platform fee we actually received for the booking in question.</p>
<p>Nothing in these terms excludes or limits liability that cannot legally be excluded — including death or personal injury caused by negligence, fraud or fraudulent misrepresentation, or your statutory rights as a consumer. If any part of these terms is unenforceable, the rest still applies.</p>

<h2>7. Taxes</h2>
<p>Each side pays its own taxes. Operators are solely responsible for declaring and paying tax on their earnings (income tax, National Insurance and VAT where applicable). Customers are responsible for any tax or charge that is legally theirs. Rescue Now accounts only for tax on its own platform fee.</p>

<h2>8. Safety and legality</h2>
<p>In a genuine emergency, or anywhere unsafe, call 999 first. Operators must only accept work they are licensed and insured to do; planned movements of vehicles that are not broken down can require an operator licence for trucks over 3,500kg, and operators must decline work they are not legal for. No operator is dispatched until their licence and hire-and-reward insurance have been checked and approved (see section 9) — that check does not make Rescue Now responsible for the operator&rsquo;s work, or for keeping the operator&rsquo;s cover in force.</p>

<h2>9. Operator documents — what we check, and what operators promise</h2>
<p>Before an operator is approved, we check the documents they upload: their driving licence and their motor insurance certificate. We record the date the check is made. The check confirms that the documents were seen by us and, on their face, appeared to cover the work and the vehicle declared, on that date. It is not a guarantee that an operator&rsquo;s cover remains in force after that date, and it does not transfer any of the operator&rsquo;s responsibilities to Rescue Now.</p>
<p>By signing up, every operator promises us that:</p>
<ul>
<li>every document they upload is genuine, complete, and theirs (or their business&rsquo;s) to rely on;</li>
<li>their driving licence and insurance will stay continuously in force while they are registered, with no gap in cover;</li>
<li>they will tell us <b>before</b> any change to their cover — including cancellation, non-renewal, or a change of vehicle or insurer — and will upload renewed documents before the current ones expire;</li>
<li>they will not accept or carry out any job at a time when their documents are expired, cancelled, or do not cover that job.</li>
</ul>
<p>An operator whose required documents are expired, cancelled or not yet checked is suspended and will not be dispatched until renewed documents have been uploaded and checked. The operator indemnifies Rescue Now against claims, losses, costs, fines and penalties that arise because the operator&rsquo;s documents were false, incomplete or not in force, or because the operator did work they were not licensed or insured to do.</p>

<h2>10. UK-wide coverage — honest availability</h2>
<p>Rescue Now accepts requests <b>all across the UK — England, Scotland, Wales and Northern Ireland</b> — and recruits operators nationwide. Our network is building, so availability depends on local operators whose documents we have checked and approved. A request is matched only where an approved operator is available; we never promise a truck where none is approved, and dispatch confirms availability and price before anything is dispatched.</p>

<h2>11. Accepting these terms</h2>
<p>By ticking the acceptance box on the rescue request or operator sign-up, you accept these terms. If you do not accept them, do not use the platform. We may update these terms; the version on this page when you book or sign up is the one that applies to that booking or sign-up.</p>

<p class="small">Rescue Now · UK-wide · <a href="/contract">Client–Operator Contract</a> · <a href="/">Home</a> · <a href="/request-rescue">Request rescue</a> · <a href="/operator-signup">Drive with us</a><br>Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</div></div></main></body></html>
"""



PRIVACY_HTML = """<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Privacy Policy — Rescue Now</title>
__RN_ICON_LINKS__
<style>
:root{--ink:#14202e;--mut:#5a6b7c;--line:#dbe3ec;--amber:#f5a623;--navy:#0f2a44}
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif;color:var(--ink);background:#f6f8fb}
.wrap{max-width:760px;margin:0 auto;padding:0 16px}
header{background:var(--navy);color:#fff;padding:26px 0 20px}
.brand{font-weight:800;letter-spacing:.14em;font-size:13px;color:var(--amber)}
h1{font-size:28px;margin:8px 0 6px;line-height:1.15}.sub{color:#c7d5e4;line-height:1.5;margin:0}
main{padding:18px 0 44px}.card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px 20px}
h2{font-size:17px;margin:22px 0 6px}h2:first-child{margin-top:0}
p,li{line-height:1.6;font-size:15px}ul{padding-left:20px;margin:6px 0}
a{color:#0b5cad}.small{font-size:12.5px;color:var(--mut);line-height:1.5}
</style></head><body>
<header><div class="wrap"><div style="display:flex;align-items:center;gap:10px">__RN_LOGO__<span class="brand">RESCUE NOW</span></div>
<h1>Privacy Policy — Rescue Now</h1>
<p class="sub">Last updated: 17 December 2026</p>
</div></header>
<main><div class="wrap"><div class="card">

<p>Rescue Now is operated by Mario-Eduard Piciu, trading as a sole trader in the United Kingdom (&ldquo;we&rdquo;, &ldquo;us&rdquo;). Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a>. Rescue Now is a booking platform that introduces customers to independent recovery operators; the recovery contract is between the customer and the operator (see our <a href="/terms">Terms</a>).</p>

<h2>What we collect</h2>
<ul>
<li><b>Customers:</b> name, phone, email, vehicle details and registration, pickup and destination locations, photos of the vehicle (used, with AI assistance, to describe its condition), your typed-name e-signature on the customer–operator contract, and payment authorisation handled by Stripe (we never see or store your full card number).</li>
<li><b>Operators:</b> name, contact details, base location, vehicle details, driving-licence and insurance documents you upload for verification, bank details for payouts, live location while you are online/accepting jobs (shown to customers only as an approximate, snapped position), and your e-signature.</li>
<li><b>Technical data</b> needed to run the service (device/browser type, error logs, IP address for security and rate-limiting).</li>
</ul>

<h2>Why we use it</h2>
<ul>
<li>To match a recovery request with an available approved operator, share the job details each side needs, provide navigation, take and split payment (75% operator / 25% platform), pay operators, and handle cancellations, attendance charges and disputes.</li>
<li>To verify operators are legally entitled to do the work (licence category and hire-and-reward insurance) before they can be dispatched.</li>
<li>To keep the platform secure and prevent fraud.</li>
</ul>

<h2>Legal bases (UK GDPR)</h2>
<p>Performance of a contract, legal obligation, legitimate interests (verification, security, fraud prevention), and consent for location while online, which you can withdraw by going offline.</p>

<h2>Sharing</h2>
<p>Job details are shared between the matched customer and operator. Data is shared with processors that host and run the platform (currently Render, Supabase, Stripe for payments and Google Gemini for photo description) under contract, or where the law requires it. We do not sell personal data.</p>

<h2>Retention</h2>
<p>Job and payment records are kept for accounting, tax and legal claims (normally six years); verification documents are kept while an operator is registered and deleted on request after they leave, subject to legal retention.</p>

<h2>Your rights</h2>
<p>Access, correction, deletion, restriction, portability and objection. Email <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a>. You may also complain to the ICO (<a href="https://ico.org.uk" target="_blank" rel="noreferrer">ico.org.uk</a>).</p>

<h2>Children</h2>
<p>The service is not directed at children.</p>

<p class="small">Rescue Now · UK-wide · <a href="/terms">Platform terms</a> · <a href="/contract">Client–Operator Contract</a> · <a href="/">Home</a> · <a href="/request-rescue">Request rescue</a> · <a href="/operator-signup">Drive with us</a><br>Contact: <a href="mailto:rescuenowuk@outlook.com">rescuenowuk@outlook.com</a> · <a href="https://www.instagram.com/rescuenowuk/" target="_blank" rel="noreferrer">Instagram @rescuenowuk</a> · <a href="https://www.facebook.com/profile.php?id=61597316173367" target="_blank" rel="noreferrer">Facebook</a></p>
</div></div></main></body></html>
"""



# Inject logo + icon links into every static page.
for _page in ("RESCUE_REQUEST_PAGE_HTML", "OPERATOR_SIGNUP_HTML",
              "OPERATOR_DOCUMENTS_HTML", "HOME_HTML", "NAVIGATE_HTML",
              "CONTRACT_ACCEPT_HTML", "TERMS_HTML", "PRIVACY_HTML"):
    globals()[_page] = (globals()[_page]
                        .replace("__RN_LOGO__", LOGO_SVG)
                        .replace("__RN_ICON_LINKS__", ICON_LINKS))
del _page


def create_app(store: Any = None) -> FastAPI:
    app = FastAPI(title="Rescue Now API", version="1.5.0")
    store = store or build_store()
    try:
        ensure_staff_from_env(store)
    except Exception:
        logger.exception("staff seed from env failed (accounts table missing? "
                         "run migrations/004_accounts.sql)")
    api_key = os.environ.get("RESCUENOW_API_KEY")

    origins = [o.strip() for o in os.environ.get("RESCUENOW_CORS_ORIGINS", "*").split(",") if o.strip()]
    app.add_middleware(
        CORSMiddleware, allow_origins=origins, allow_methods=["*"], allow_headers=["*"],
    )

    @app.middleware("http")
    async def request_id_middleware(request: Request, call_next: Any) -> Any:
        request_id = request.headers.get("X-Request-ID") or _new_id()
        response = await call_next(request)
        response.headers["X-Request-ID"] = request_id
        return response

    # Lazy automation ticker: while the service is receiving traffic
    # (operators share location every ~20s when online), run the dispatch
    # tick at most once a minute and the document-expiry sweep at most
    # once a day, in a background thread, so offer fallover, no-show
    # flags and automatic suspensions happen without an external cron.
    _tick_state = {"dispatch": 0.0, "expiry": 0.0}
    _tick_lock = _threading.Lock()

    def _maybe_tick() -> None:
        now = _time.monotonic()
        due = []
        with _tick_lock:
            if now - _tick_state["dispatch"] >= 60:
                _tick_state["dispatch"] = now
                due.append(("dispatch", run_dispatch_tick))
            if now - _tick_state["expiry"] >= 86400:
                _tick_state["expiry"] = now
                due.append(("expiry", run_expiry_sweep))
        for _name, _fn in due:
            def _run(fn: Any = _fn, name: str = _name) -> None:
                try:
                    fn(store)
                except Exception:
                    logger.exception("automation tick failed: %s", name)
            _threading.Thread(target=_run, daemon=True).start()

    @app.middleware("http")
    async def automation_tick_middleware(request: Request, call_next: Any) -> Any:
        _maybe_tick()
        return await call_next(request)

    @app.exception_handler(Exception)
    async def unhandled(request: Request, exc: Exception) -> Any:
        logger.exception("unhandled error on %s", request.url.path)
        from fastapi.responses import JSONResponse

        return JSONResponse(status_code=500, content={"detail": "internal server error", "path": request.url.path})

    def require_api_key(x_api_key: Optional[str] = Header(default=None)) -> None:
        if api_key and x_api_key != api_key:
            raise HTTPException(status_code=401, detail="invalid or missing API key")

    def has_valid_key(x_api_key: Optional[str]) -> bool:
        # Dev mode (no key configured) counts as authorised, matching
        # require_api_key's behaviour.
        return not api_key or x_api_key == api_key

    # -- helpers -----------------------------------------------------------
    def resolve_distance(body: Any) -> tuple[Decimal, str]:
        if body.distance_miles is not None:
            return Decimal(str(body.distance_miles)), "provided"
        coords = (body.pickup_lat, body.pickup_lng, body.dropoff_lat, body.dropoff_lng)
        if all(c is not None for c in coords):
            straight = haversine_miles(*coords)  # type: ignore[arg-type]
            return (straight * ROAD_FACTOR).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP), "estimated_from_coordinates"
        raise HTTPException(
            status_code=422,
            detail="provide distance_miles, or pickup/dropoff lat+lng to estimate it",
        )

    def resolve_ooh(body: Any, rule: dict[str, Any]) -> bool:
        if body.out_of_hours is not None:
            return bool(body.out_of_hours)
        when = body.scheduled_at or datetime.now(timezone.utc)
        return is_out_of_hours(when, rule)

    # Manual adverse-weather override set via POST /admin/weather-override
    # ({"mode": "on"|"off"|None, "reason": str|None}); None = automatic.
    weather_override: dict[str, Any] = {"mode": None, "reason": None}

    def resolve_weather(body: Any) -> Optional[dict[str, Any]]:
        """Adverse-weather trigger for this quote. A manual dispatch
        override (endpoint state first, then the RESCUENOW_WEATHER_OVERRIDE
        env var) wins over the automatic Met Office check. Returns
        {"trigger", "reason"} or None; never raises — no weather data
        means no uplift, and a quote is never blocked by the check."""
        mode = weather_override.get("mode")
        reason = weather_override.get("reason")
        if mode is None:
            env_mode = os.environ.get("RESCUENOW_WEATHER_OVERRIDE", "").strip().lower()
            if env_mode in ("on", "off"):
                mode = env_mode
                reason = os.environ.get("RESCUENOW_WEATHER_OVERRIDE_REASON", "").strip() or None
        if mode == "off":
            logger.info("weather uplift: manual override OFF — no uplift")
            return None
        if mode == "on":
            r = reason or "Adverse weather — dispatch override"
            logger.info("weather uplift: manual override ON (%s)", r)
            return {"trigger": "manual_override", "reason": r}
        try:
            found = met_office_warning_for(
                getattr(body, "pickup_lat", None), getattr(body, "pickup_lng", None),
                getattr(body, "pickup_location", None))
        except Exception:
            logger.warning("weather uplift: met office check raised", exc_info=True)
            return None
        if found:
            logger.info("weather uplift: met_office trigger (%s)", found["reason"])
        return found

    def location_text(body: Any, kind: str) -> str:
        text = getattr(body, f"{kind}_location") or getattr(body, f"{kind}_postcode")
        lat, lng = getattr(body, f"{kind}_lat"), getattr(body, f"{kind}_lng")
        if not text and lat is not None and lng is not None:
            text = f"{lat},{lng}"
        if not text:
            raise HTTPException(status_code=422, detail=f"{kind}_location (or postcode/coords) is required to store a job")
        return text

    def price(body: Any) -> tuple[dict[str, Any], dict[str, Any], str]:
        vehicle = getattr(body, "vehicle_type", None) or body.vehicle_class
        if vehicle not in VEHICLE_CLASSES:
            raise HTTPException(status_code=422, detail=f"vehicle_class must be one of {VEHICLE_CLASSES}")
        rule = store.get_active_pricing_rule()
        distance, source = resolve_distance(body)
        ooh = resolve_ooh(body, rule)
        weather = resolve_weather(body)
        extras = [e.model_dump() for e in body.extras]
        tariff = getattr(body, "request_type", None) or getattr(body, "tariff", "emergency") or "emergency"
        if tariff not in TARIFFS:
            raise HTTPException(status_code=422, detail="tariff/request_type must be emergency or planned")
        breakdown = compute_quote(rule, vehicle, distance, ooh, extras, tariff=tariff, weather=weather)
        return rule, breakdown, source

    def store_job_and_quote(body: Any, customer: dict[str, Any], rule: dict[str, Any],
                            breakdown: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        now = _now_iso()
        job = {
            "id": _new_id(),
            "customer_id": customer["id"],
            "driver_id": None,
            "pickup_location": location_text(body, "pickup"),
            "dropoff_location": location_text(body, "dropoff"),
            "status": "quoted",
            "vehicle_id": None,
            "organisation_id": None,
            "job_type": getattr(body, "job_type", "breakdown"),
            "pickup_lat": body.pickup_lat, "pickup_lng": body.pickup_lng,
            "dropoff_lat": body.dropoff_lat, "dropoff_lng": body.dropoff_lng,
            "pickup_postcode": body.pickup_postcode, "dropoff_postcode": body.dropoff_postcode,
            "distance_miles": breakdown["distance_miles"],
            "scheduled_at": body.scheduled_at.isoformat() if body.scheduled_at else None,
            "customer_notes": getattr(body, "issue_description", None),
            "access_notes": getattr(body, "access_notes", None),
            "booked_for_name": customer["name"], "booked_for_phone": customer["phone"],
            "quote_id": None, "created_at": now, "updated_at": now,
        }
        job = store.create_job(job)
        quote = {
            "id": _new_id(), "job_id": job["id"], "pricing_rule_id": rule.get("id"),
            "vehicle_class": breakdown["vehicle_class"],
            "distance_miles": breakdown["distance_miles"],
            "base_fee_pence": breakdown["base_fee_pence"],
            "mileage_pence": breakdown["mileage_pence"],
            "uplift_pence": breakdown["uplift_pence"],
            "weather_uplift_pence": breakdown["weather_uplift_pence"],
            "weather_reason": breakdown.get("weather_reason"),
            "weather_trigger": breakdown.get("weather_trigger"),
            "extras_pence": breakdown["extras_pence"],
            "extras": breakdown["extras"],
            "total_pence": breakdown["total_pence"],
            "driver_payout_pence": breakdown["driver_payout_pence"],
            "platform_fee_pence": breakdown["platform_fee_pence"],
            "status": "draft", "expires_at": None, "created_at": now,
        }
        quote = store.create_quote(quote)
        job = store.update_job(job["id"], {"quote_id": quote["id"]}) or job
        store.add_event({
            "id": _new_id(), "job_id": job["id"], "actor_id": None,
            "event_type": "status_change", "from_status": None, "to_status": "quoted",
            "lat": None, "lng": None, "metadata": {"quote_id": quote["id"]},
            "created_at": now,
        })
        return job, quote

    def job_view(job: dict[str, Any], *, full: bool = False) -> dict[str, Any]:
        out = dict(job)
        if job.get("quote_id"):
            quote = store.get_quote(job["quote_id"])
            if quote:
                out["quote"] = quote_view(quote)
        if full:
            out["payments"] = [payment_view(p) for p in store.list_payments(job["id"])]
            out["events"] = store.list_events(job["id"])
        return out

    def _event_meta(ev: dict[str, Any]) -> dict[str, Any]:
        meta = ev.get("metadata") or {}
        if isinstance(meta, str):
            try:
                meta = json.loads(meta)
            except ValueError:
                meta = {}
        return meta if isinstance(meta, dict) else {}

    def find_job_by_reference(reference: str) -> Optional[tuple[dict[str, Any], dict[str, Any]]]:
        ref = reference.strip().upper()
        for job in store.all_jobs():
            for ev in store.list_events(job["id"]):
                meta = _event_meta(ev)
                if str(meta.get("reference") or "").upper() == ref:
                    return job, meta
        return None

    def acceptance_record(role: str, signature_name: str, request: Optional[Request]) -> dict[str, Any]:
        return {
            "role": role, "signature_name": signature_name.strip(),
            "accepted_at": _now_iso(), "contract_version": CONTRACT_VERSION,
            "ip": (request.client.host if request and request.client else None),
            "user_agent": (request.headers.get("user-agent") if request else None),
        }

    def payment_view(p: dict[str, Any]) -> dict[str, Any]:
        out = dict(p)
        for field in ("amount_pence", "platform_fee_pence", "driver_payout_pence", "tip_pence"):
            if out.get(field) is not None:
                out[field.replace("_pence", "_gbp")] = gbp(int(out[field]))
        return out

    # -- health & pricing ----------------------------------------------------
    @app.get("/", tags=["health"])
    def health(request: Request) -> Any:
        # Browsers get the customer home; monitors/API clients get JSON.
        if "text/html" in request.headers.get("accept", ""):
            from fastapi.responses import HTMLResponse
            return HTMLResponse(HOME_HTML)
        return {
            "status": "ok",
            "service": "rescuenow",
            "version": "1.10.0",
            "auth": "enabled" if api_key else "dev-mode (no API key set)",
            "persistence": store.persistence,
            "features": ["quotes", "jobs", "drivers", "payments", "stats", "operator_signups", "rescue_requests", "operator_documents", "photo_describe", "live_map", "navigation", "uk_wide", "weather_uplift"],
        }

    @app.get("/app", tags=["health"])
    def home_page() -> Any:
        from fastapi.responses import HTMLResponse
        return HTMLResponse(HOME_HTML)


    @app.get("/favicon.svg", tags=["health"], include_in_schema=False)
    @app.get("/logo.svg", tags=["health"], include_in_schema=False)
    def favicon_svg() -> Any:
        from fastapi.responses import Response
        return Response(FAVICON_SVG, media_type="image/svg+xml",
                        headers={"Cache-Control": "public, max-age=604800"})

    @app.get("/favicon.ico", tags=["health"], include_in_schema=False)
    def favicon_ico() -> Any:
        from fastapi.responses import Response
        return Response(base64.b64decode(FAVICON_PNG_B64), media_type="image/png",
                        headers={"Cache-Control": "public, max-age=604800"})

    @app.get("/apple-touch-icon.png", tags=["health"], include_in_schema=False)
    def apple_touch_icon() -> Any:
        from fastapi.responses import Response
        return Response(base64.b64decode(APPLE_TOUCH_ICON_PNG_B64),
                        media_type="image/png",
                        headers={"Cache-Control": "public, max-age=604800"})

    @app.get("/manifest.json", tags=["health"], include_in_schema=False)
    def pwa_manifest() -> Any:
        from fastapi.responses import Response
        return Response(PWA_MANIFEST_JSON, media_type="application/manifest+json",
                        headers={"Cache-Control": "public, max-age=86400"})

    @app.get("/icon-192.webp", tags=["health"], include_in_schema=False)
    def icon_192() -> Any:
        from fastapi.responses import Response
        return Response(base64.b64decode(ICON_192_WEBP_B64), media_type="image/webp",
                        headers={"Cache-Control": "public, max-age=604800"})

    @app.get("/icon-512.webp", tags=["health"], include_in_schema=False)
    def icon_512() -> Any:
        from fastapi.responses import Response
        return Response(base64.b64decode(ICON_512_WEBP_B64), media_type="image/webp",
                        headers={"Cache-Control": "public, max-age=604800"})

    @app.get("/sw.js", tags=["health"], include_in_schema=False)
    def service_worker() -> Any:
        from fastapi.responses import Response
        return Response(SERVICE_WORKER_JS, media_type="application/javascript",
                        headers={"Cache-Control": "no-cache"})

    @app.get("/terms", tags=["health"], include_in_schema=False)
    def terms_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(TERMS_HTML)

    @app.get("/privacy", tags=["health"], include_in_schema=False)
    def privacy_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(PRIVACY_HTML)

    @app.get("/contract", tags=["health"], include_in_schema=False)
    def contract_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(contract_html())

    @app.get("/auth-check", tags=["health"])
    def auth_check(request: Request) -> dict[str, Any]:
        """Diagnostic: reports key/header lengths only, never values."""
        header = request.headers.get("x-api-key")
        return {
            "env_key_set": bool(api_key),
            "env_key_length": len(api_key) if api_key else 0,
            "header_present": header is not None,
            "header_length": len(header) if header else 0,
            "match": bool(api_key) and header == api_key,
        }

    @app.get("/pricing", tags=["pricing"])
    def get_pricing() -> dict[str, Any]:
        # Public: prices are shown to customers in the app, so no key.
        rule = store.get_active_pricing_rule()
        return {
            "rule": rule,
            "included_miles": float(INCLUDED_MILES),
            "tier_break_miles": float(TIER_BREAK_MILES),
            "long_rate_pence": LONG_RATE_PENCE,
            "base_fee_gbp": gbp(int(rule["base_fee_pence"])),
            "min_fare_gbp": gbp(int(rule["min_fare_pence"])),
            "cancellation_fee_gbp": gbp(int(rule["cancellation_fee_pence"])),
            "tariffs": {k: {**v, "base_fee_gbp": gbp(v["base_fee_pence"]),
                            "min_fare_gbp": gbp(v["min_fare_pence"]),
                            "attendance_fee_gbp": gbp(v["attendance_fee_pence"]),
                            "cancellation_fee_gbp": gbp(v["cancellation_fee_pence"]),
                            "included_miles": float(INCLUDED_MILES),
                            "driver_payout_pct": 75} for k, v in TARIFFS.items()},
            "weather_uplift": {
                "pct": WEATHER_UPLIFT_PCT,
                "combined_cap_pct": UPLIFT_CAP_PCT,
                "note": ("Prices may include an adverse-weather uplift of up to 15% during Met Office "
                         "weather warnings affecting the pickup area; it is always shown itemised in "
                         "the quote before booking and forms part of the price you accept. Combined "
                         "with any out-of-hours uplift, total uplift never exceeds 25%. Cancellation "
                         "and attendance fees never carry the uplift."),
            },
        }

    @app.get("/admin/weather-override", tags=["pricing"], dependencies=[Depends(require_api_key)])
    def get_weather_override() -> dict[str, Any]:
        return {
            "override": dict(weather_override),
            "env_override": os.environ.get("RESCUENOW_WEATHER_OVERRIDE") or None,
            "weather_uplift_pct": WEATHER_UPLIFT_PCT,
            "uplift_cap_pct": UPLIFT_CAP_PCT,
        }

    @app.post("/admin/weather-override", tags=["pricing"], dependencies=[Depends(require_api_key)])
    def set_weather_override(body: WeatherOverrideIn) -> dict[str, Any]:
        """Dispatch manual override for the adverse-weather uplift:
        mode "on" forces it (with a reason), "off" suppresses it even
        during warnings, "auto" returns to the Met Office check."""
        if body.mode not in ("on", "off", "auto"):
            raise HTTPException(status_code=422, detail="mode must be on, off or auto")
        weather_override["mode"] = None if body.mode == "auto" else body.mode
        weather_override["reason"] = (body.reason or "").strip() or None
        logger.info("weather uplift: override set mode=%s reason=%s",
                    body.mode, weather_override["reason"])
        return {"override": dict(weather_override)}

    # -- quotes --------------------------------------------------------------
    @app.post("/quotes", tags=["quotes"])
    def create_quote(body: QuoteIn, x_api_key: Optional[str] = Header(default=None)) -> dict[str, Any]:
        # Public in compute-only mode: pricing a rescue stores nothing, so
        # the customer app needs no shared secret. Storing a quote (which
        # creates customer + job rows) requires a valid API key.
        rule, breakdown, source = price(body)
        result: dict[str, Any] = {
            "quote": quote_view(breakdown),
            "distance_source": source,
            "pricing_rule": rule.get("name"),
            "stored": False,
        }
        if body.customer is not None and not has_valid_key(x_api_key):
            result["note"] = "quote computed only; a valid API key is required to save it"
        if body.customer is not None and has_valid_key(x_api_key):
            customer = store.find_or_create_customer(body.customer.name, body.customer.phone, body.customer.email)
            job, quote = store_job_and_quote(body, customer, rule, breakdown)
            result.update({
                "stored": True,
                "job_id": job["id"],
                "quote_id": quote["id"],
                "job_status": job["status"],
                "customer_id": customer["id"],
                "quote": quote_view({**breakdown, **quote}),
            })
        return result

    # -- jobs ------------------------------------------------------------------
    @app.post("/jobs", tags=["jobs"], status_code=201, dependencies=[Depends(require_api_key)])
    def create_job(body: JobIn) -> dict[str, Any]:
        if body.job_type not in JOB_TYPES:
            raise HTTPException(status_code=422, detail=f"job_type must be one of {JOB_TYPES}")
        # Confirm an existing quoted job.
        target_id = body.job_id
        if body.quote_id and not target_id:
            quote = store.get_quote(body.quote_id)
            if quote is None:
                raise HTTPException(status_code=404, detail="quote not found")
            target_id = quote["job_id"]
        if target_id:
            job = store.get_job(target_id)
            if job is None:
                raise HTTPException(status_code=404, detail="job not found")
            if job["status"] != "quoted":
                raise HTTPException(status_code=409, detail=f"job is {job['status']}, only a quoted job can be confirmed")
            updates: dict[str, Any] = {"status": "requested"}
            if body.issue_description:
                updates["customer_notes"] = body.issue_description
            if body.access_notes:
                updates["access_notes"] = body.access_notes
            if body.scheduled_at:
                updates["scheduled_at"] = body.scheduled_at.isoformat()
            job = store.update_job(job["id"], updates) or job
            if job.get("quote_id"):
                store.update_quote_status(job["quote_id"], "accepted")
            store.add_event({
                "id": _new_id(), "job_id": job["id"], "actor_id": None,
                "event_type": "status_change", "from_status": "quoted", "to_status": "requested",
                "lat": None, "lng": None, "metadata": {}, "created_at": _now_iso(),
            })
            return job_view(job, full=True)
        # Fresh job: price it, store it, confirm it in one call.
        if body.customer is not None:
            customer = store.find_or_create_customer(body.customer.name, body.customer.phone, body.customer.email)
        elif body.customer_id:
            customer = store.get_user(body.customer_id)
            if customer is None:
                raise HTTPException(status_code=404, detail="customer not found")
        else:
            raise HTTPException(status_code=422, detail="customer details or customer_id are required to create a job")
        rule, breakdown, _source = price(body)
        job, _quote = store_job_and_quote(body, customer, rule, breakdown)
        job = store.update_job(job["id"], {"status": "requested"}) or job
        store.update_quote_status(_quote["id"], "accepted")
        store.add_event({
            "id": _new_id(), "job_id": job["id"], "actor_id": None,
            "event_type": "status_change", "from_status": "quoted", "to_status": "requested",
            "lat": None, "lng": None, "metadata": {}, "created_at": _now_iso(),
        })
        return job_view(job, full=True)

    @app.get("/jobs", tags=["jobs"], dependencies=[Depends(require_api_key)])
    def list_jobs(
        status: Optional[str] = Query(default=None),
        driver_id: Optional[str] = Query(default=None),
        customer_id: Optional[str] = Query(default=None),
        limit: int = Query(default=100, ge=1, le=500),
        offset: int = Query(default=0, ge=0),
    ) -> dict[str, Any]:
        if status is not None and status not in JOB_STATUSES:
            raise HTTPException(status_code=422, detail=f"status must be one of {JOB_STATUSES}")
        jobs, total = store.list_jobs(status=status, driver_id=driver_id,
                                      customer_id=customer_id, limit=limit, offset=offset)
        return {
            "items": [job_view(j) for j in jobs], "total": total,
            "limit": limit, "offset": offset,
            "has_more": offset + len(jobs) < total,
            "next_offset": offset + len(jobs) if offset + len(jobs) < total else None,
        }

    @app.get("/jobs/{job_id}", tags=["jobs"], dependencies=[Depends(require_api_key)])
    def get_job(job_id: str) -> dict[str, Any]:
        job = store.get_job(job_id)
        if job is None:
            raise HTTPException(status_code=404, detail="job not found")
        return job_view(job, full=True)

    @app.patch("/jobs/{job_id}", tags=["jobs"], dependencies=[Depends(require_api_key)])
    def patch_job(job_id: str, body: JobPatch) -> dict[str, Any]:
        job = store.get_job(job_id)
        if job is None:
            raise HTTPException(status_code=404, detail="job not found")
        fields = body.model_dump(exclude_unset=True)
        if not fields:
            raise HTTPException(status_code=422, detail="no fields to update")
        updates: dict[str, Any] = {}
        cancellation_fee = 0
        attendance_fee = 0
        new_status = fields.get("status")
        if new_status is not None:
            if new_status not in JOB_STATUSES:
                raise HTTPException(status_code=422, detail=f"status must be one of {JOB_STATUSES}")
            current = job["status"]
            allowed = set(TRANSITIONS.get(current, ()))
            if current not in TERMINAL_STATUSES:
                allowed.add("cancelled")
            if new_status == current:
                pass  # idempotent no-op
            elif new_status not in allowed:
                raise HTTPException(
                    status_code=409,
                    detail=f"invalid transition {current} -> {new_status}; allowed: {sorted(allowed)}",
                )
            else:
                updates["status"] = new_status
                now = _now_iso()
                if new_status == "assigned":
                    updates["assigned_at"] = now
                elif new_status == "arrived_pickup":
                    updates["arrived_at"] = now
                elif new_status == "loaded":
                    updates["loaded_at"] = now
                elif new_status == "delivered":
                    updates["delivered_at"] = now
                elif new_status == "cancelled":
                    updates["cancelled_at"] = now
                    if current in FEE_FROM_STATUSES:
                        cancellation_fee = int(TARIFFS["emergency"]["cancellation_fee_pence"])
                elif new_status == "attended_misdescribed":
                    # Operator attended but the job cannot proceed because the
                    # vehicle differs materially from its description (or the
                    # customer is a no-show at the agreed location). The
                    # minimum fare is charged as the attendance fee and split
                    # at the normal payout rate, so the operator is paid for
                    # attending. Evidence photos are recorded via job events.
                    updates["cancelled_at"] = now
                    attendance_fee = int(TARIFFS["emergency"]["attendance_fee_pence"])
        if fields.get("driver_id") is not None:
            driver = store.get_driver(fields["driver_id"])
            if driver is None:
                raise HTTPException(status_code=404, detail="driver not found")
            updates["driver_id"] = fields["driver_id"]
            if (new_status or job["status"]) == "assigned" and not job.get("assigned_at"):
                updates["assigned_at"] = _now_iso()
        if new_status == "assigned" and not (updates.get("driver_id") or job.get("driver_id")):
            raise HTTPException(status_code=422, detail="driver_id is required when assigning a job")
        for key in ("cancellation_reason", "cancelled_by", "customer_notes", "access_notes"):
            if fields.get(key) is not None:
                updates[key] = fields[key]
        if fields.get("scheduled_at") is not None:
            updates["scheduled_at"] = fields["scheduled_at"].isoformat()
        updated = store.update_job(job_id, updates) or job
        if updates.get("status"):
            meta: dict[str, Any] = {}
            if cancellation_fee:
                meta["cancellation_fee_pence"] = cancellation_fee
            if attendance_fee:
                rule = store.get_active_pricing_rule()
                meta["attendance_fee_pence"] = attendance_fee
                meta["attendance_operator_pence"] = int(
                    (Decimal(attendance_fee) * Decimal(75) / Decimal(100))
                    .quantize(Decimal("1"), rounding=ROUND_HALF_UP))
            store.add_event({
                "id": _new_id(), "job_id": job_id, "actor_id": fields.get("cancelled_by"),
                "event_type": "status_change", "from_status": job["status"],
                "to_status": updates["status"], "lat": None, "lng": None,
                "metadata": meta,
                "created_at": _now_iso(),
            })
        view = job_view(updated, full=True)
        view["cancellation_fee_pence"] = cancellation_fee
        view["cancellation_fee_gbp"] = gbp(cancellation_fee)
        view["attendance_fee_pence"] = attendance_fee
        view["attendance_fee_gbp"] = gbp(attendance_fee)
        if attendance_fee:
            rule = store.get_active_pricing_rule()
            op = int((Decimal(attendance_fee) * Decimal(75) / Decimal(100))
                     .quantize(Decimal("1"), rounding=ROUND_HALF_UP))
            view["attendance_operator_pence"] = op
            view["attendance_operator_gbp"] = gbp(op)
            view["attendance_platform_pence"] = attendance_fee - op
            view["attendance_platform_gbp"] = gbp(attendance_fee - op)
        return view

    # -- payments (record-only) ------------------------------------------------
    @app.post("/jobs/{job_id}/payment", tags=["payments"], status_code=201,
              dependencies=[Depends(require_api_key)])
    def record_payment(job_id: str, body: PaymentIn) -> dict[str, Any]:
        job = store.get_job(job_id)
        if job is None:
            raise HTTPException(status_code=404, detail="job not found")
        if body.status not in PAYMENT_STATUSES:
            raise HTTPException(status_code=422, detail=f"status must be one of {PAYMENT_STATUSES}")
        rule = store.get_active_pricing_rule()
        payout_pct = Decimal(75)
        quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
        if quote and int(quote["total_pence"]) > 0:
            payout_pct = Decimal(int(quote["driver_payout_pence"])) * 100 / Decimal(int(quote["total_pence"]))
        payout = _pence(Decimal(body.amount_pence) * payout_pct / 100)
        payment = {
            "id": _new_id(), "job_id": job_id, "customer_id": job["customer_id"],
            "provider": body.method, "provider_payment_intent_id": body.provider_payment_intent_id,
            "amount_pence": body.amount_pence, "tip_pence": body.tip_pence,
            "platform_fee_pence": body.amount_pence - payout,
            "driver_payout_pence": payout, "refunded_pence": body.refunded_pence,
            "status": body.status, "created_at": _now_iso(), "updated_at": _now_iso(),
        }
        stored = store.create_payment(payment)
        store.add_event({
            "id": _new_id(), "job_id": job_id, "actor_id": None,
            "event_type": "payment", "from_status": None, "to_status": None,
            "lat": None, "lng": None,
            "metadata": {"payment_id": stored["id"], "amount_pence": body.amount_pence, "status": body.status},
            "created_at": _now_iso(),
        })
        return payment_view(stored)

    # -- automated Stripe payments (test-mode safe; see payments_stripe.py) --
    def _job_tariff(job_id: str, override: Optional[str]) -> str:
        if override in TARIFFS:
            return override  # type: ignore[return-value]
        for ev in store.list_events(job_id):
            meta = _event_meta(ev)
            if meta.get("request_type") in TARIFFS:
                return meta["request_type"]
        return "emergency"

    def _stripe_client() -> stripe_pay.StripeClient:
        try:
            return stripe_pay.StripeClient.from_env(
                transport=getattr(app.state, "stripe_transport", None))
        except stripe_pay.PaymentsDisabled as exc:
            raise HTTPException(status_code=503, detail=str(exc))

    @app.get("/payments/config", tags=["payments"])
    def payments_config() -> dict[str, Any]:
        mode = stripe_pay.payments_mode()
        return {"provider": "stripe", "mode": mode, "enabled": mode != "disabled",
                "operator_pct": 75, "platform_pct": 25}

    @app.post("/jobs/{job_id}/checkout", tags=["payments"],
              dependencies=[Depends(require_api_key)])
    def create_checkout(job_id: str, body: CheckoutIn) -> dict[str, Any]:
        """Create a hosted Stripe Checkout link that pre-authorises the
        exact quoted amount (manual capture). Dispatch sends the link to
        the customer; nothing is charged until outcome capture."""
        job = store.get_job(job_id)
        if job is None:
            raise HTTPException(status_code=404, detail="job not found")
        quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
        amount = body.amount_pence or (int(quote["total_pence"]) if quote else None)
        if not amount:
            raise HTTPException(status_code=422, detail="job has no quote to charge")
        tariff = _job_tariff(job_id, body.tariff)
        reference = "RNJ-" + job_id.replace("-", "")[:6].upper()
        customer = store.get_user(job["customer_id"]) or {}
        base_url = os.environ.get(
            "PUBLIC_BASE_URL", "https://rescuenow-backend.onrender.com").rstrip("/")
        client = _stripe_client()
        try:
            session = client.create_rescue_checkout(
                job_id=job_id, reference=reference, amount_pence=amount,
                tariff=tariff, customer_email=customer.get("email"),
                base_url=base_url)
        except stripe_pay.StripeError as exc:
            raise HTTPException(status_code=502, detail=f"Stripe: {exc.message}")
        operator, platform = stripe_pay.split_pence(amount)
        payment = store.create_payment({
            "id": _new_id(), "job_id": job_id, "customer_id": job["customer_id"],
            "provider": "stripe",
            # Checkout session id until the webhook supplies the intent id.
            "provider_payment_intent_id": session.get("payment_intent") or session["id"],
            "amount_pence": amount, "tip_pence": 0,
            "platform_fee_pence": platform, "driver_payout_pence": operator,
            "refunded_pence": 0, "status": "requires_payment",
            "created_at": _now_iso(), "updated_at": _now_iso(),
        })
        store.add_event({
            "id": _new_id(), "job_id": job_id, "actor_id": None,
            "event_type": "payment_checkout_created", "from_status": None,
            "to_status": None, "lat": None, "lng": None,
            "metadata": {"payment_id": payment["id"], "amount_pence": amount,
                         "tariff": tariff, "mode": stripe_pay.payments_mode()},
            "created_at": _now_iso(),
        })
        return {"checkout_url": session["url"], "reference": reference,
                "amount_pence": amount, "amount_gbp": gbp(amount),
                "operator_payout_pence": operator, "platform_fee_pence": platform,
                "mode": stripe_pay.payments_mode(), "payment": payment_view(payment)}

    @app.post("/jobs/{job_id}/payment/capture", tags=["payments"],
              dependencies=[Depends(require_api_key)])
    def capture_payment(job_id: str, body: CaptureIn) -> dict[str, Any]:
        """Capture the right slice of the hold for the job outcome:
        full price, cancellation fee, attendance fee, or release (£0)."""
        job = store.get_job(job_id)
        if job is None:
            raise HTTPException(status_code=404, detail="job not found")
        if body.outcome not in stripe_pay.CAPTURE_OUTCOMES:
            raise HTTPException(
                status_code=422,
                detail=f"outcome must be one of {stripe_pay.CAPTURE_OUTCOMES}")
        payments = [p for p in store.list_payments(job_id)
                    if p.get("provider") == "stripe"
                    and p.get("status") in ("pre_authorised", "requires_payment")]
        if not payments:
            raise HTTPException(status_code=409,
                                detail="no pre-authorised Stripe payment for this job")
        payment = payments[-1]
        intent_id = payment["provider_payment_intent_id"]
        if not str(intent_id).startswith("pi_"):
            raise HTTPException(
                status_code=409,
                detail="customer has not completed checkout yet (no PaymentIntent)")
        tariff = _job_tariff(job_id, body.tariff)
        fees = TARIFFS[tariff]
        amount = stripe_pay.capture_amount_pence(
            body.outcome, int(payment["amount_pence"]),
            int(fees["cancellation_fee_pence"]), int(fees["attendance_fee_pence"]))
        client = _stripe_client()
        try:
            if amount == 0:
                client.cancel_payment_intent(intent_id)
                new_status = "cancelled"
            else:
                client.capture_payment_intent(intent_id, amount)
                new_status = "captured"
        except stripe_pay.StripeError as exc:
            raise HTTPException(status_code=502, detail=f"Stripe: {exc.message}")
        operator, platform = stripe_pay.split_pence(amount)
        updated = store.update_payment(payment["id"], {
            "status": new_status, "amount_pence": amount,
            "driver_payout_pence": operator, "platform_fee_pence": platform,
            "updated_at": _now_iso(),
        }) or payment
        store.add_event({
            "id": _new_id(), "job_id": job_id, "actor_id": None,
            "event_type": "payment_captured" if amount else "payment_released",
            "from_status": None, "to_status": None, "lat": None, "lng": None,
            "metadata": {"payment_id": payment["id"], "outcome": body.outcome,
                         "tariff": tariff, "captured_pence": amount,
                         "operator_payout_pence": operator},
            "created_at": _now_iso(),
        })
        return {"outcome": body.outcome, "tariff": tariff,
                "captured_pence": amount, "captured_gbp": gbp(amount),
                "operator_payout_pence": operator, "platform_fee_pence": platform,
                "payment": payment_view(updated)}

    @app.post("/webhooks/stripe", tags=["payments"], include_in_schema=False)
    async def stripe_webhook(request: Request) -> dict[str, Any]:
        """Verified Stripe events drive payment state. Unsigned or stale
        events are rejected; unknown events are acknowledged and ignored."""
        payload = await request.body()
        secret = os.environ.get("STRIPE_WEBHOOK_SECRET", "")
        if not stripe_pay.verify_webhook_signature(
                payload, request.headers.get("stripe-signature", ""), secret):
            raise HTTPException(status_code=400, detail="invalid webhook signature")
        event = json.loads(payload or b"{}")
        obj = (event.get("data") or {}).get("object") or {}
        intent_id = obj.get("payment_intent") or obj.get("id")
        status_by_event = {
            "checkout.session.completed": "pre_authorised",
            "payment_intent.amount_capturable_updated": "pre_authorised",
            "payment_intent.succeeded": "captured",
            "payment_intent.canceled": "cancelled",
            "payment_intent.payment_failed": "failed",
        }
        new_status = status_by_event.get(event.get("type", ""))
        if new_status and intent_id:
            payment = store.get_payment_by_intent(intent_id)
            if payment is None and obj.get("metadata", {}).get("job_id"):
                # Checkout stored the session id; match by job instead.
                for p in store.list_payments(obj["metadata"]["job_id"]):
                    if p.get("provider") == "stripe" and p.get("status") == "requires_payment":
                        payment = p
                        break
            if payment is not None:
                fields: dict[str, Any] = {"status": new_status,
                                          "updated_at": _now_iso()}
                if str(intent_id).startswith("pi_"):
                    fields["provider_payment_intent_id"] = intent_id
                store.update_payment(payment["id"], fields)
                if new_status == "failed":
                    _enqueue_staff(store, "payment_hold_failed",
                                   f"Stripe reported a failed payment hold for job "
                                   f"{payment['job_id']} (payment {payment['id']}).",
                                   job_id=payment["job_id"])
        return {"received": True}

    # -- drivers -----------------------------------------------------------------
    @app.post("/drivers", tags=["drivers"], status_code=201, dependencies=[Depends(require_api_key)])
    def create_driver(body: DriverIn) -> dict[str, Any]:
        for v in body.vehicles:
            if v.vehicle_type not in DRIVER_VEHICLE_TYPES:
                raise HTTPException(status_code=422, detail=f"vehicle_type must be one of {DRIVER_VEHICLE_TYPES}")
        area_id = body.service_area_id
        if area_id is None and body.service_area:
            area = store.find_service_area(body.service_area)
            if area is None:
                raise HTTPException(status_code=422, detail=f"unknown service area: {body.service_area}")
            area_id = area["id"]
        now = _now_iso()
        user = {
            "id": _new_id(), "name": body.name, "phone": body.phone,
            "role": "driver", "email": body.email, "created_at": now,
        }
        profile = {
            "user_id": user["id"], "licence_categories": body.licence_categories,
            "licence_expiry": body.licence_expiry, "verification_status": "pending",
            "service_area_id": area_id, "base_lat": body.base_lat, "base_lng": body.base_lng,
            "service_radius_km": body.service_radius_km, "is_online": body.is_online,
            "payouts_enabled": False, "created_at": now, "updated_at": now,
        }
        vehicles = []
        for v in body.vehicles:
            vehicles.append({
                "id": _new_id(), "driver_id": user["id"], "vehicle_type": v.vehicle_type,
                "make": v.make, "model": v.model, "registration": v.registration.upper(),
                "max_payload_kg": v.max_payload_kg, "max_length_m": v.max_length_m,
                "has_winch": v.has_winch, "low_clearance_capable": v.low_clearance_capable,
                "mot_expiry": v.mot_expiry, "insurance_expiry": v.insurance_expiry,
                "is_active": True, "created_at": now, "updated_at": now,
            })
        try:
            return store.create_driver(user, profile, vehicles)
        except Exception as exc:
            if "unique" in str(exc).lower() or "duplicate" in str(exc).lower():
                raise HTTPException(status_code=409, detail="a vehicle registration is already registered")
            raise

    @app.get("/drivers", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def list_drivers(
        verification_status: Optional[str] = Query(default=None),
        is_online: Optional[bool] = Query(default=None),
        service_area_id: Optional[str] = Query(default=None),
        vehicle_type: Optional[str] = Query(default=None),
        limit: int = Query(default=100, ge=1, le=500),
        offset: int = Query(default=0, ge=0),
    ) -> dict[str, Any]:
        if verification_status is not None and verification_status not in VERIFICATION_STATUSES:
            raise HTTPException(status_code=422, detail=f"verification_status must be one of {VERIFICATION_STATUSES}")
        if vehicle_type is not None and vehicle_type not in DRIVER_VEHICLE_TYPES:
            raise HTTPException(status_code=422, detail=f"vehicle_type must be one of {DRIVER_VEHICLE_TYPES}")
        drivers, total = store.list_drivers(
            verification_status=verification_status, is_online=is_online,
            service_area_id=service_area_id, vehicle_type=vehicle_type,
            limit=limit, offset=offset,
        )
        return {
            "items": drivers, "total": total, "limit": limit, "offset": offset,
            "has_more": offset + len(drivers) < total,
            "next_offset": offset + len(drivers) if offset + len(drivers) < total else None,
        }

    @app.get("/drivers/{driver_id}", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def get_driver(driver_id: str) -> dict[str, Any]:
        driver = store.get_driver(driver_id)
        if driver is None:
            raise HTTPException(status_code=404, detail="driver not found")
        return driver

    @app.patch("/drivers/{driver_id}", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def patch_driver(driver_id: str, body: DriverPatch) -> dict[str, Any]:
        if store.get_driver(driver_id) is None:
            raise HTTPException(status_code=404, detail="driver not found")
        fields = body.model_dump(exclude_unset=True)
        if not fields:
            raise HTTPException(status_code=422, detail="no fields to update")
        if fields.get("verification_status") is not None and fields["verification_status"] not in VERIFICATION_STATUSES:
            raise HTTPException(status_code=422, detail=f"verification_status must be one of {VERIFICATION_STATUSES}")
        profile_fields = {k: v for k, v in fields.items() if k != "is_active"}
        user_fields = {}
        if "is_active" in fields:
            user_fields["is_active"] = fields["is_active"]
        if fields.get("current_lat") is not None or fields.get("current_lng") is not None:
            profile_fields["location_updated_at"] = _now_iso()
        return store.update_driver(driver_id, profile_fields, user_fields)


    # -- operator self-registration -------------------------------------------
    @app.get("/operator-signup", tags=["drivers"], include_in_schema=False)
    def operator_signup_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(OPERATOR_SIGNUP_HTML)

    @app.post("/operator-signups", tags=["drivers"], status_code=201)
    def create_operator_signup(body: OperatorSignupIn, request: Request) -> dict[str, Any]:
        # Public, but pending-only: a sign-up can never dispatch itself.
        if body.website.strip():
            raise HTTPException(status_code=422, detail="could not process this sign-up")
        if not body.consent:
            raise HTTPException(status_code=422, detail="please tick the consent box to register")
        if not body.contract_accepted or len((body.contract_signature_name or "").strip()) < 2:
            raise HTTPException(status_code=422, detail="please tick the contract box and type your full name to e-sign the standing Client-Operator Recovery Contract")
        signup_code = os.environ.get("RESCUENOW_SIGNUP_CODE")
        if signup_code and (body.invite_code or "").strip() != signup_code:
            raise HTTPException(status_code=403, detail="invite code not recognised — check the code Mario sent you")
        digits = _normalise_phone(body.phone)
        if len(digits) < 10:
            raise HTTPException(status_code=422, detail="enter a valid UK mobile number")
        if body.email and "@" not in body.email:
            raise HTTPException(status_code=422, detail="enter a valid email address")
        if body.vehicle_type not in DRIVER_VEHICLE_TYPES:
            raise HTTPException(status_code=422, detail=f"vehicle_type must be one of {DRIVER_VEHICLE_TYPES}")
        from datetime import date as _date

        for field in ("licence_expiry", "hire_reward_expiry", "mot_expiry"):
            value = getattr(body, field)
            if value:
                try:
                    _date.fromisoformat(value)
                except ValueError:
                    raise HTTPException(status_code=422, detail=f"{field} must be a date (YYYY-MM-DD)")
        existing = store.find_driver_by_phone(body.phone)
        if existing is not None:
            raise HTTPException(
                status_code=409,
                detail="this mobile number is already registered with Rescue Now — Mario will be in touch; no need to sign up twice",
            )
        area = store.find_service_area("Slough & Berkshire")
        now = _now_iso()
        user = {
            "id": _new_id(), "name": body.name.strip(), "phone": body.phone.strip(),
            "role": "driver", "email": (body.email or "").strip() or None, "created_at": now,
        }
        profile = {
            "user_id": user["id"],
            "licence_categories": [c.strip()[:10] for c in body.licence_categories if c.strip()],
            "licence_expiry": body.licence_expiry,
            "verification_status": "pending",
            "service_area_id": area["id"] if area else None,
            "base_lat": None, "base_lng": None,
            "service_radius_km": round(body.service_radius_miles * 1.60934),
            "is_online": False, "payouts_enabled": False,
            "created_at": now, "updated_at": now,
        }
        vehicles = [{
            "id": _new_id(), "driver_id": user["id"], "vehicle_type": body.vehicle_type,
            "make": body.vehicle_make, "model": body.vehicle_model,
            "registration": body.registration.upper().replace(" ", ""),
            "max_payload_kg": body.max_payload_kg, "max_length_m": None,
            "has_winch": body.has_winch, "low_clearance_capable": False,
            "mot_expiry": body.mot_expiry, "insurance_expiry": body.hire_reward_expiry,
            "is_active": True, "created_at": now, "updated_at": now,
        }]
        try:
            driver = store.create_driver(user, profile, vehicles)
        except Exception as exc:
            if "unique" in str(exc).lower() or "duplicate" in str(exc).lower():
                raise HTTPException(status_code=409, detail="that vehicle registration is already registered — Mario will be in touch")
            raise
        reference = "RN-" + user["id"].replace("-", "")[:6].upper()
        details = {
            "reference": reference, "source": "operator-signup-page",
            "base_area": body.base_area.strip(),
            "service_radius_miles": body.service_radius_miles,
            "hours_text": body.hours_text,
            "hire_reward_expiry": body.hire_reward_expiry,
            "vehicles_carried_limit_gbp": body.vehicles_carried_limit_gbp,
            "declares_hire_reward": body.declares_hire_reward,
            "kit": {"winch": body.has_winch, "jump_pack": body.has_jump_pack,
                    "straps": body.has_straps, "skates": body.has_skates},
            "motorway_work": body.motorway_work,
            "standing_contract_acceptance": acceptance_record(
                "operator", body.contract_signature_name or body.name, request),
        }
        signup_recorded = True
        try:
            store.create_operator_signup({
                "id": _new_id(), "driver_id": user["id"], "reference": reference,
                "status": "pending_verification", "details": details,
                "created_at": now, "updated_at": now,
            })
        except Exception:
            # Driver row exists either way; the sign-up log is best-effort so a
            # missing migration never loses an operator.
            logger.exception("operator_signups insert failed for driver %s", user["id"])
            signup_recorded = False
        return {
            "reference": reference,
            "driver_id": driver["id"],
            "status": "pending_verification",
            "signup_recorded": signup_recorded,
            "message": "You're registered with Rescue Now. Upload your licence and insurance photos now so Mario can verify and activate you.",
            "next_steps": [
                "Upload a photo of your driving licence (front) on the documents page",
                "Upload your hire-and-reward insurance certificate showing the expiry date",
                "Mario verifies your documents and activates you for dispatch",
                "Test dispatch call, then your first paid job",
            ],
            "documents_url": "/operator-documents",
        }


    # -- operator document upload ----------------------------------------------
    _DOC_TYPES = {"driving_licence", "insurance_certificate", "mot_certificate", "other"}
    _DOC_EXT = {"image/jpeg": "jpg", "image/png": "png", "image/webp": "webp",
                "image/heic": "heic", "image/heif": "heif", "application/pdf": "pdf"}

    def _verified_signup(reference: str, phone: str) -> dict[str, Any]:
        signup = store.find_signup_by_reference(reference)
        if signup is None:
            raise HTTPException(status_code=404, detail="reference not recognised — check your sign-up reference")
        driver = store.get_driver(signup["driver_id"]) if signup.get("driver_id") else None
        registered = (driver or {}).get("phone") or (signup.get("details") or {}).get("phone") or ""
        if _normalise_phone(phone) != _normalise_phone(registered):
            raise HTTPException(status_code=403, detail="mobile number does not match this reference")
        return signup


    @app.get("/contract/accept", tags=["jobs"], include_in_schema=False)
    def contract_accept_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(CONTRACT_ACCEPT_HTML)

    @app.post("/api/v1/contract-accept", tags=["jobs"])
    def contract_accept(body: ContractAcceptIn, request: Request) -> dict[str, Any]:
        """Operator e-signs the client-operator contract for one job.
        Identity = operator reference + registered mobile (same check as
        document upload); job found by reference, token checked if given."""
        if not body.accepted:
            raise HTTPException(status_code=422, detail="please tick the acceptance box to e-sign the contract")
        signup = _verified_signup(body.operator_reference.strip().upper(), body.phone)
        found = find_job_by_reference(body.job_reference)
        if found is None:
            raise HTTPException(status_code=404, detail="job reference not recognised — check the reference dispatch gave you")
        job, meta = found
        if body.token and body.token != meta.get("contract_token"):
            raise HTTPException(status_code=403, detail="contract token does not match this job")
        driver = store.get_driver(signup["driver_id"]) if signup.get("driver_id") else None
        record = acceptance_record("operator", body.signature_name, request)
        record["operator_reference"] = signup.get("reference")
        record["operator_name"] = (driver or {}).get("name") or body.signature_name.strip()
        store.add_event({
            "id": _new_id(), "job_id": job["id"], "actor_id": signup.get("driver_id"),
            "event_type": "contract_acceptance", "from_status": job.get("status"),
            "to_status": job.get("status"), "lat": None, "lng": None,
            "metadata": {"reference": meta.get("reference"),
                         "operator_contract_acceptance": record},
            "created_at": _now_iso(),
        })
        token = meta.get("contract_token")
        return {
            "reference": meta.get("reference"), "accepted": True,
            "contract_url": f"/contract/{meta.get('reference')}?token={token}" if token else None,
            "message": "You have e-signed the Client-Operator Recovery Contract for this job. The contract is between you and the client; Rescue Now is booking technology only.",
        }

    @app.get("/contract/{job_reference}", tags=["jobs"], include_in_schema=False)
    def contract_filled_page(job_reference: str, token: Optional[str] = Query(default=None),
                             x_api_key: Optional[str] = Header(default=None)) -> Any:
        from fastapi.responses import HTMLResponse

        found = find_job_by_reference(job_reference)
        if found is None:
            raise HTTPException(status_code=404, detail="contract not found")
        job, meta = found
        if not (has_valid_key(x_api_key) and x_api_key) and token != meta.get("contract_token"):
            raise HTTPException(status_code=403, detail="this contract link needs its private token — use the link from your booking confirmation")
        operator_acceptance = None
        for ev in store.list_events(job["id"]):
            m = _event_meta(ev)
            if m.get("operator_contract_acceptance"):
                operator_acceptance = m["operator_contract_acceptance"]
        quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
        view = {
            "reference": meta.get("reference"), "request_type": meta.get("request_type"),
            "client_name": job.get("booked_for_name"),
            "operator_name": (operator_acceptance or {}).get("operator_name"),
            "operator_reference": (operator_acceptance or {}).get("operator_reference"),
            "vehicle_class": (quote or {}).get("vehicle_class") or meta.get("vehicle_class"),
            "vehicle_registration": job.get("vehicle_registration") or meta.get("vehicle_registration"),
            "pickup_location": job.get("pickup_location"), "pickup_postcode": job.get("pickup_postcode"),
            "dropoff_location": job.get("dropoff_location"), "dropoff_postcode": job.get("dropoff_postcode"),
            "distance_miles": job.get("distance_miles"),
            "price_gbp": gbp(int(quote["total_pence"])) if quote and quote.get("total_pence") is not None else None,
            "issue_description": job.get("customer_notes"),
            "client_acceptance": meta.get("client_contract_acceptance"),
            "operator_acceptance": operator_acceptance,
        }
        return HTMLResponse(contract_html(view))

    @app.get("/operator-documents", tags=["drivers"], include_in_schema=False)
    def operator_documents_page() -> Any:
        from fastapi.responses import HTMLResponse

        return HTMLResponse(OPERATOR_DOCUMENTS_HTML)

    @app.post("/operator-documents", tags=["drivers"], status_code=201)
    async def upload_operator_document(
        reference: str = Form(...), phone: str = Form(...), doc_type: str = Form(...),
        file: UploadFile = File(...),
    ) -> dict[str, Any]:
        if doc_type not in _DOC_TYPES:
            raise HTTPException(status_code=422, detail="unknown document type")
        ext = _DOC_EXT.get((file.content_type or "").lower())
        if ext is None:
            raise HTTPException(status_code=415, detail="please upload a photo (JPG/PNG) or PDF")
        signup = _verified_signup(reference, phone)
        data = await file.read()
        if len(data) == 0:
            raise HTTPException(status_code=422, detail="the file looks empty — please try again")
        if len(data) > 10 * 1024 * 1024:
            raise HTTPException(status_code=413, detail="file is over 10 MB — please use a smaller photo")
        driver_id = signup["driver_id"]
        path = f"{driver_id}/{doc_type}-{int(_time.time())}.{ext}"
        try:
            store.store_document_bytes(path, data, file.content_type)
            doc = store.add_driver_document({
                "id": _new_id(), "driver_id": driver_id, "doc_type": doc_type,
                "storage_path": path, "verification_status": "pending",
                "created_at": _now_iso(),
            })
        except Exception:
            logger.exception("document upload failed for %s", reference)
            raise HTTPException(status_code=503, detail="upload failed on our side — please try again in a minute")
        # Full-auto verification: every upload re-runs the checks over the
        # operator's whole file. Never fail the upload because of it.
        if _env_flag("RESCUENOW_AUTO_VERIFY", True):
            try:
                run_auto_verification(store, driver_id, trigger="document_upload")
            except Exception:
                logger.exception("auto-verification failed for driver %s", driver_id)
        return {"reference": signup["reference"], "doc_type": doc_type, "document_id": doc["id"],
                "status": "pending", "message": "Document received — Mario will verify it."}

    @app.get("/operator-documents/status", tags=["drivers"])
    def operator_documents_status(reference: str = Query(...), phone: str = Query(...)) -> dict[str, Any]:
        signup = _verified_signup(reference, phone)
        docs = store.list_driver_documents(signup["driver_id"])
        return {"reference": signup["reference"],
                "documents": [{"doc_type": d["doc_type"], "status": d.get("verification_status", "pending"),
                               "uploaded_at": d.get("created_at")} for d in docs]}

    @app.get("/operator-signups/{reference}/documents", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def list_signup_documents(reference: str) -> dict[str, Any]:
        signup = store.find_signup_by_reference(reference)
        if signup is None:
            raise HTTPException(status_code=404, detail="reference not recognised")
        docs = store.list_driver_documents(signup["driver_id"])
        out = []
        for d in docs:
            out.append({"id": d["id"], "doc_type": d["doc_type"], "status": d.get("verification_status", "pending"),
                        "uploaded_at": d.get("created_at"), "storage_path": d["storage_path"],
                        "view_url": store.document_signed_url(d["storage_path"])})
        return {"reference": signup["reference"], "driver_id": signup["driver_id"], "documents": out}

    @app.get("/operator-signups", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def list_operator_signups(
        limit: int = Query(default=100, ge=1, le=500),
        offset: int = Query(default=0, ge=0),
    ) -> dict[str, Any]:
        try:
            items, total = store.list_operator_signups(limit=limit, offset=offset)
        except Exception:
            raise HTTPException(status_code=503, detail="operator_signups table not available — run migrations/002_operator_signups.sql")
        enriched = []
        for item in items:
            driver = store.get_driver(item["driver_id"]) if item.get("driver_id") else None
            enriched.append({
                **item,
                "driver": None if driver is None else {
                    "id": driver["id"], "name": driver["name"], "phone": driver["phone"],
                    "verification_status": driver["verification_status"],
                    "vehicles": driver["vehicles"],
                },
            })
        return {"items": enriched, "total": total, "limit": limit, "offset": offset}

    # -- customer rescue requests (public page) -----------------------------------
    @app.get("/request-rescue", tags=["jobs"], include_in_schema=False)
    def request_rescue_page():
        from fastapi.responses import HTMLResponse

        return HTMLResponse(RESCUE_REQUEST_PAGE_HTML)

    @app.post("/api/v1/photo-describe", tags=["jobs"])
    def photo_describe(body: PhotoDescribeIn, request: Request) -> dict[str, Any]:
        """Public, rate-limited: AI description from mandatory customer photos."""
        ip = request.client.host if request.client else "unknown"
        now = _time.time()
        hits = [t for t in _photo_rate.get(ip, []) if now - t < 3600]
        if len(hits) >= 10:
            raise HTTPException(status_code=429, detail={
                "error": "rate_limited",
                "message": "Too many photo descriptions — please type the description yourself; your photo is still required."})
        hits.append(now); _photo_rate[ip] = hits
        total = 0
        for ph in body.photos:
            if ph.mime_type not in PHOTO_MIMES:
                raise HTTPException(status_code=422, detail="photos must be JPEG, PNG or WebP")
            try:
                raw = base64.b64decode(ph.data_base64, validate=True)
            except Exception:
                raise HTTPException(status_code=422, detail="photo data is not valid base64")
            if len(raw) > 4_000_000:
                raise HTTPException(status_code=413, detail="each photo must be under 4 MB")
            total += len(raw)
        if total > 12_000_000:
            raise HTTPException(status_code=413, detail="photos total over 12 MB")
        return call_gemini_photo_describe(body.photos, body.context).model_dump()

    @app.post("/rescue-requests", tags=["jobs"], status_code=201)
    def create_rescue_request(body: RescueRequestIn, request: Request) -> dict[str, Any]:
        if body.website:
            raise HTTPException(status_code=422, detail="submission rejected")
        if not body.consent:
            raise HTTPException(status_code=422, detail="please tick the consent box so we can contact you about your rescue")
        if not body.contract_accepted or len((body.contract_signature_name or "").strip()) < 2:
            raise HTTPException(status_code=422, detail="please tick the contract box and type your full name to e-sign the Client-Operator Recovery Contract")
        if body.request_type not in ("emergency", "planned"):
            raise HTTPException(status_code=422, detail="request_type must be emergency or planned")
        if body.job_type not in JOB_TYPES:
            raise HTTPException(status_code=422, detail=f"job_type must be one of {JOB_TYPES}")
        if body.photo_count < 1:
            raise HTTPException(status_code=422, detail="a photo of your vehicle is required — take or upload at least one photo so dispatch can verify the vehicle and condition")
        if body.request_type == "planned" and body.scheduled_at is None:
            raise HTTPException(status_code=422, detail="planned movements need a date and time")
        digits = _normalise_phone(body.phone)
        if len(digits) < 10:
            raise HTTPException(status_code=422, detail="enter a valid UK mobile number")
        if body.email and "@" not in body.email:
            raise HTTPException(status_code=422, detail="enter a valid email address")
        triage = {
            "rolls_freely": body.rolls_freely,
            "wheels_attached": body.wheels_attached,
            "multistorey_or_underground": body.multistorey_or_underground,
            "has_keys": body.has_keys,
            "accident_damage_affects_loading": body.accident_damage_affects_loading,
        }
        triage_lines = []
        labels = {
            "rolls_freely": "Rolls freely", "wheels_attached": "All wheels attached/inflated",
            "multistorey_or_underground": "Multi-storey/underground",
            "has_keys": "Keys available", "accident_damage_affects_loading": "Damage affecting loading",
        }
        for key, value in triage.items():
            if value is not None:
                triage_lines.append(f"{labels[key]}: {'yes' if value else 'no'}")
        access_notes = "Triage — " + "; ".join(triage_lines) if triage_lines else None
        job_body = JobIn(
            customer=CustomerIn(name=body.name.strip(), phone=body.phone.strip(), email=body.email),
            vehicle_class=body.vehicle_class,
            vehicle_registration=body.vehicle_registration,
            job_type=body.job_type,
            pickup_location=body.pickup_location, dropoff_location=body.dropoff_location,
            pickup_postcode=body.pickup_postcode, dropoff_postcode=body.dropoff_postcode,
            distance_miles=body.distance_miles, scheduled_at=body.scheduled_at,
            issue_description=body.issue_description, access_notes=access_notes,
        )
        customer = store.find_or_create_customer(job_body.customer.name, job_body.customer.phone, job_body.customer.email)
        rule, breakdown, _source = price(job_body)
        job, quote = store_job_and_quote(job_body, customer, rule, breakdown)
        job = store.update_job(job["id"], {"status": "requested"}) or job
        store.update_quote_status(quote["id"], "accepted")
        reference = "RNJ-" + job["id"].replace("-", "")[:6].upper()
        contract_token = secrets.token_urlsafe(24)
        client_acceptance = acceptance_record("client", body.contract_signature_name or body.name, request)
        store.add_event({
            "id": _new_id(), "job_id": job["id"], "actor_id": None,
            "event_type": "status_change", "from_status": "quoted", "to_status": "requested",
            "lat": None, "lng": None,
            "metadata": {"source": "request-rescue-page", "reference": reference,
                         "request_type": body.request_type, "triage": triage, "photo_count": body.photo_count, "photo_described": body.photo_described,
                         "contract_token": contract_token, "client_contract_acceptance": client_acceptance,
                         "vehicle_registration": body.vehicle_registration, "vehicle_class": body.vehicle_class},
            "created_at": _now_iso(),
        })
        # Automation (Phase 2): create the Stripe hold automatically when
        # Stripe is configured, then start dispatch. Both are best-effort —
        # a failure here never loses the customer's request; exceptions land
        # on the staff queue instead.
        if stripe_pay.payments_mode() in ("test", "live"):
            try:
                checkout = create_checkout(job["id"], CheckoutIn())
                store.add_event({
                    "id": _new_id(), "job_id": job["id"], "actor_id": None,
                    "event_type": "payment_checkout_auto", "from_status": None,
                    "to_status": None, "lat": None, "lng": None,
                    "metadata": {"checkout_url": checkout.get("checkout_url"),
                                 "source": "auto_dispatch"},
                    "created_at": _now_iso(),
                })
            except Exception:
                logger.exception("automatic checkout creation failed for job %s", job["id"])
                _enqueue_staff(store, "payment_hold_failed",
                               f"Automatic Stripe checkout creation failed for job "
                               f"{job['id']}.", job_id=job["id"])
        if _env_flag("RESCUENOW_AUTO_DISPATCH", True):
            try:
                start_dispatch(store, job["id"])
            except Exception:
                logger.exception("auto-dispatch kick failed for job %s", job["id"])
        return {
            "reference": reference,
            "contract_url": f"/contract/{reference}?token={contract_token}",
            "job_id": job["id"],
            "status": "requested",
            "request_type": body.request_type,
            "quote": quote_view({**breakdown, **quote}),
            "message": ("Your rescue request is in. Rescue Now dispatch will call you shortly "
                        "to confirm details, take the card pre-authorisation and assign "
                        "your operator."),
            "next_steps": [
                "Keep your phone handy — dispatch calls to confirm pickup, destination and price",
                "A card pre-authorisation is taken at confirmation (it counts toward your job price)",
                "Your operator's name, vehicle and ETA are sent once assigned",
                "Price is based on the condition you described — if the vehicle differs materially on arrival we may re-quote, and the attendance fee (£90 emergency / £65 planned) applies if the job cannot proceed",
                "Your e-signed Client-Operator Contract is linked below — the operator e-signs it too when accepting your job",
            ],
        }

    @app.get("/rescue-requests", tags=["jobs"], dependencies=[Depends(require_api_key)])
    def list_rescue_requests(
        limit: int = Query(default=100, ge=1, le=500),
        offset: int = Query(default=0, ge=0),
    ) -> dict[str, Any]:
        jobs, total = store.list_jobs(status="requested", limit=limit, offset=offset)
        items = []
        for job in jobs:
            view = job_view(job, full=True)
            ref = None
            for ev in view.get("events", []):
                meta = ev.get("metadata") or {}
                if isinstance(meta, str):
                    try:
                        meta = json.loads(meta)
                    except ValueError:
                        meta = {}
                if meta.get("reference"):
                    ref = meta["reference"]
                    view["request_type"] = meta.get("request_type")
                    view["triage"] = meta.get("triage")
            view["reference"] = ref or ("RNJ-" + job["id"].replace("-", "")[:6].upper())
            items.append(view)
        return {"items": items, "total": total, "limit": limit, "offset": offset}


    # -- live operator locations + navigation -------------------------------
    @app.post("/api/v1/operator-location", tags=["drivers"])
    def post_operator_location(body: OperatorLocationIn) -> dict[str, Any]:
        """Opt-in operator location sharing. Public feed stays approximate."""
        ref = body.operator_reference.strip().upper()
        if not _OPERATOR_REF_RE.match(ref):
            raise HTTPException(status_code=422, detail="operator_reference must look like RN-XXXXXX")
        with _location_lock:
            _prune_locations()
            if not body.sharing:
                _operator_locations.pop(ref, None)
                return {"sharing": False, "operator_reference": ref}
            if body.lat is None or body.lng is None:
                raise HTTPException(status_code=422, detail="lat and lng are required while sharing")
            if body.status not in ("available", "busy", "en_route"):
                raise HTTPException(status_code=422, detail="status must be available, busy or en_route")
            _operator_locations[ref] = {
                "lat": body.lat, "lng": body.lng, "heading": body.heading,
                "speed_mph": body.speed_mph, "status": body.status,
                "updated_at_epoch": _time.time(), "updated_at": _now_iso(),
            }
        return {"sharing": True, "operator_reference": ref,
                "public_area": _area_label(body.lat, body.lng),
                "note": "Customers see only an approximate ~1km area; exact position is dispatch-only."}

    @app.get("/api/v1/operators-live", tags=["drivers"])
    def operators_live_public() -> dict[str, Any]:
        """Public approximate operator areas. No names, phones or plates, ever."""
        with _location_lock:
            _prune_locations()
            items = list(_operator_locations.values())
        operators, by_area = [], {}
        for v in items:
            area = _area_label(v["lat"], v["lng"])
            by_area[area] = by_area.get(area, 0) + 1
            operators.append({
                "approx_lat": _approx_coord(v["lat"], 0.01),
                "approx_lng": _approx_coord(v["lng"], 0.015),
                "area": area, "status": v["status"],
            })
        return {"count": len(operators), "by_area": by_area, "operators": operators,
                "privacy": "Approximate ~1km areas only; exact locations are dispatch-only.",
                "empty_message": ("Operators joining — coverage building."
                                  if not operators else None)}

    @app.get("/api/v1/operators-live/exact", tags=["drivers"],
             dependencies=[Depends(require_api_key)])
    def operators_live_exact() -> dict[str, Any]:
        """Dispatch-only exact operator positions."""
        with _location_lock:
            _prune_locations()
            items = {k: dict(v) for k, v in _operator_locations.items()}
        return {"count": len(items), "operators": [
            {"operator_reference": ref, **{k: v[k] for k in
             ("lat", "lng", "heading", "speed_mph", "status", "updated_at")}}
            for ref, v in items.items()]}

    @app.get("/navigate", tags=["health"], include_in_schema=False)
    def navigate_page() -> Any:
        from fastapi.responses import HTMLResponse
        return HTMLResponse(NAVIGATE_HTML)

    # -- stats ---------------------------------------------------------------------
    @app.get("/stats", tags=["stats"], dependencies=[Depends(require_api_key)])
    def stats() -> dict[str, Any]:
        jobs = store.all_jobs()
        by_status: dict[str, int] = {s: 0 for s in JOB_STATUSES}
        for j in jobs:
            by_status[j["status"]] = by_status.get(j["status"], 0) + 1
        payments = store.all_payments()
        captured = [p for p in payments if p["status"] in ("captured", "partially_refunded")]
        gross = sum(int(p["amount_pence"]) - int(p.get("refunded_pence") or 0) for p in captured)
        payout_total = sum(int(p["driver_payout_pence"]) for p in captured)
        platform_total = sum(int(p["platform_fee_pence"]) for p in captured)
        completed = by_status.get("completed", 0)
        return {
            "jobs_total": len(jobs),
            "jobs_by_status": by_status,
            "jobs_completed": completed,
            "jobs_cancelled": by_status.get("cancelled", 0),
            "drivers_total": store.count_drivers(),
            "drivers_approved": store.count_drivers(verification_status="approved"),
            "drivers_online": store.count_drivers(is_online=True),
            "payments_captured": len(captured),
            "gross_revenue_pence": gross,
            "gross_revenue_gbp": gbp(gross),
            "driver_payouts_pence": payout_total,
            "driver_payouts_gbp": gbp(payout_total),
            "platform_fees_pence": platform_total,
            "platform_fees_gbp": gbp(platform_total),
            "average_completed_job_gbp": gbp(gross // completed) if completed else None,
        }

    # -- authenticated portals (Phase 1) + automation surfaces (Phase 2) ----
    from fastapi.responses import HTMLResponse, RedirectResponse

    PORTAL_CSS = """
  :root{--navy:#0e1626;--amber:#ffb400;--ink:#101828;--mut:#5b6b82;--line:#d9e1ee;--ok:#0a7d4f;--err:#b3261e;--warn:#9a6a00}
  *{box-sizing:border-box} body{margin:0;font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;color:var(--ink);background:#eef2f8}
  header{background:var(--navy);color:#fff;padding:22px 18px} header h1{margin:0;font-size:22px} header p{margin:6px 0 0;color:#c8d4ea;font-size:14px}
  header nav{margin-top:10px} header nav a{color:#ffd25e;margin-right:14px;font-size:14px}
  main{max-width:860px;margin:0 auto;padding:18px 14px 40px}
  .card{background:#fff;border:1px solid var(--line);border-radius:14px;padding:18px;margin-bottom:14px}
  label{display:block;font-weight:600;font-size:14px;margin:12px 0 5px}
  input,select,textarea{width:100%;padding:11px;border:1px solid var(--line);border-radius:9px;font-size:16px;background:#fff}
  button{padding:11px 18px;border:0;border-radius:10px;background:var(--amber);color:#141414;font-size:15px;font-weight:700;margin-top:12px;cursor:pointer}
  button.ghost{background:#eef2f8;color:var(--ink);border:1px solid var(--line)}
  .hint{color:var(--mut);font-size:13px;margin-top:4px}
  .errbox{background:#fdecea;color:var(--err);border:1px solid #f5c6c0;padding:10px 12px;border-radius:9px;font-size:14px;margin-top:12px}
  .okbox{background:#e8f7f0;color:var(--ok);border:1px solid #bfe6d4;padding:10px 12px;border-radius:9px;font-size:14px;margin-top:12px}
  table{width:100%;border-collapse:collapse;font-size:14px}
  th,td{text-align:left;padding:8px 6px;border-bottom:1px solid var(--line);vertical-align:top}
  .badge{font-weight:700;font-size:12px;padding:3px 9px;border-radius:99px;background:#eef2f8;color:var(--mut)}
  .badge.done{background:#e8f7f0;color:var(--ok)} .badge.bad{background:#fdecea;color:var(--err)}
  .badge.soon{background:#fff4d6;color:var(--warn)}
  form.inline{display:inline} form.inline button{margin-top:0;padding:6px 12px;font-size:13px}
"""

    def _esc(value: Any) -> str:
        return _html.escape(str(value if value is not None else ""))

    def _portal_page(title: str, body: str, account: Optional[dict[str, Any]] = None) -> Any:
        nav = ""
        if account:
            links = {"customer": '<a href="/account">My bookings</a>',
                     "driver": '<a href="/driver">Driver dashboard</a>',
                     "staff": '<a href="/staff">Staff dashboard</a>'}.get(account.get("role"), "")
            nav = (f"<nav>{links}<a href=\"/request-rescue\">Request rescue</a>"
                   f"<a href=\"/logout\">Log out ({_esc(account.get('email'))})</a></nav>")
        html_doc = f"""<!DOCTYPE html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rescue Now — {_esc(title)}</title>{ICON_LINKS}<style>{PORTAL_CSS}</style></head>
<body><header><div style="display:flex;align-items:center;gap:12px">{LOGO_SVG}<h1>Rescue Now — {_esc(title)}</h1></div>{nav}</header>
<main>{body}</main></body></html>"""
        return HTMLResponse(html_doc)

    def _expiry_html(raw: Optional[str]) -> str:
        parsed = _parse_date(raw)
        if parsed is None:
            return '<span class="badge">no date on file</span>'
        days = (parsed - _today_london()).days
        if days < 0:
            return f'<span class="badge bad">EXPIRED {abs(days)}d ago ({_esc(raw)})</span>'
        if days <= 30:
            return f'<span class="badge soon">expires in {days}d ({_esc(raw)})</span>'
        return f'<span class="badge done">in date to {_esc(raw)}</span>'

    def _session_account(request: Request) -> Optional[dict[str, Any]]:
        payload = parse_session_token(request.cookies.get(SESSION_COOKIE))
        if not payload:
            return None
        account = store.get_account(payload.get("aid") or "")
        if account is None:
            return None
        return account

    def _require_role(role: str):
        def dependency(request: Request) -> dict[str, Any]:
            account = _session_account(request)
            if account is None:
                raise HTTPException(
                    status_code=303,
                    headers={"Location": f"/login?next={request.url.path}"})
            if account.get("role") != role:
                raise HTTPException(status_code=403,
                                    detail=f"this area is for {role} accounts")
            return account
        return dependency

    require_customer = _require_role("customer")
    require_driver = _require_role("driver")
    require_staff = _require_role("staff")

    def _set_session(response: Any, account: dict[str, Any]) -> Any:
        response.set_cookie(
            SESSION_COOKIE, make_session_token(account), httponly=True,
            samesite="lax", path="/", max_age=SESSION_TTL_SECONDS,
            secure=_is_production_env())
        return response

    def _role_home(account: dict[str, Any]) -> str:
        return {"customer": "/account", "driver": "/driver",
                "staff": "/staff"}.get(account.get("role"), "/")

    def _safe_next(next_url: Optional[str], account: dict[str, Any]) -> str:
        if next_url and next_url.startswith("/") and not next_url.startswith("//"):
            return next_url
        return _role_home(account)

    def _login_page(error: str = "", next_url: str = "") -> Any:
        body = f"""
<div class="card">
  <p>Log in to your Rescue Now account. Customers see their bookings, operators
  see their verification, documents and jobs.</p>
  {f'<div class="errbox">{_esc(error)}</div>' if error else ''}
  <form method="post" action="/login">
    <input type="hidden" name="next" value="{_esc(next_url)}">
    <label for="email">Email</label>
    <input id="email" name="email" type="email" autocomplete="email" required>
    <label for="password">Password</label>
    <input id="password" name="password" type="password" autocomplete="current-password" required>
    <button type="submit">Log in</button>
  </form>
  <p class="hint">New customer? <a href="/register">Create an account</a> ·
  Operator? <a href="/register/driver">Claim your driver account</a> with your
  reference (e.g. RN-ABC123) and registered mobile · New operator?
  <a href="/operator-signup">Sign up to drive</a></p>
</div>"""
        return _portal_page("Log in", body)

    @app.get("/login", include_in_schema=False)
    def login_page(next: str = "") -> Any:
        return _login_page(next_url=next)

    @app.post("/login", include_in_schema=False)
    def login_submit(email: str = Form(...), password: str = Form(...),
                     next: str = Form("")) -> Any:
        account = store.find_account_by_email(email.strip().lower())
        if account is None or not verify_password(password, account["password_hash"]):
            return _login_page("Email or password not recognised.", next)
        return _set_session(RedirectResponse(_safe_next(next, account), status_code=303), account)

    @app.get("/logout", include_in_schema=False)
    @app.post("/logout", include_in_schema=False)
    def logout() -> Any:
        response = RedirectResponse("/", status_code=303)
        response.delete_cookie(SESSION_COOKIE, path="/")
        return response

    def _register_page(error: str = "") -> Any:
        body = f"""
<div class="card">
  <p>Create a customer account to see your Rescue Now bookings in one place.
  Booking a rescue never needs an account — this just links your bookings to you.</p>
  {f'<div class="errbox">{_esc(error)}</div>' if error else ''}
  <form method="post" action="/register">
    <label for="name">Full name</label>
    <input id="name" name="name" autocomplete="name" required>
    <label for="email">Email</label>
    <input id="email" name="email" type="email" autocomplete="email" required>
    <label for="phone">Mobile number (the one you book with)</label>
    <input id="phone" name="phone" inputmode="tel" autocomplete="tel" required>
    <label for="password">Password (8+ characters)</label>
    <input id="password" name="password" type="password" autocomplete="new-password" required>
    <button type="submit">Create account</button>
  </form>
</div>"""
        return _portal_page("Create account", body)

    @app.get("/register", include_in_schema=False)
    def register_page() -> Any:
        return _register_page()

    @app.post("/register", include_in_schema=False)
    def register_submit(name: str = Form(...), email: str = Form(...),
                        phone: str = Form(...), password: str = Form(...)) -> Any:
        email = email.strip().lower()
        if len(password) < 8:
            return _register_page("Password must be at least 8 characters.")
        if store.find_account_by_email(email) is not None:
            return _register_page("An account with that email already exists — log in instead.")
        if len(_normalise_phone(phone)) < 10:
            return _register_page("Enter a valid UK mobile number.")
        user = store.find_customer_by_phone(phone)
        if user is None:
            user = store.find_user_by_email(email, role="customer")
        if user is None:
            user = store.find_or_create_customer(name.strip(), phone.strip(), email)
        if store.find_account_by_user_id(user["id"]) is not None:
            return _register_page("That booking record already has an account — log in instead.")
        account = store.create_account({
            "id": _new_id(), "email": email, "phone": phone.strip(),
            "name": name.strip(), "password_hash": hash_password(password),
            "role": "customer", "user_id": user["id"],
            "created_at": _now_iso(), "updated_at": _now_iso(),
        })
        return _set_session(RedirectResponse("/account", status_code=303), account)

    def _driver_claim_page(error: str = "") -> Any:
        body = f"""
<div class="card">
  <p>Operators: claim your driver account with the reference from your sign-up
  (e.g. RN-ABC123) and the mobile number you registered with — the same pair
  you use to upload documents.</p>
  {f'<div class="errbox">{_esc(error)}</div>' if error else ''}
  <form method="post" action="/register/driver">
    <label for="reference">Operator reference</label>
    <input id="reference" name="reference" autocomplete="off" placeholder="RN-" required>
    <label for="phone">Registered mobile number</label>
    <input id="phone" name="phone" inputmode="tel" autocomplete="tel" required>
    <label for="email">Email for this account</label>
    <input id="email" name="email" type="email" autocomplete="email" required>
    <label for="password">Password (8+ characters)</label>
    <input id="password" name="password" type="password" autocomplete="new-password" required>
    <button type="submit">Claim driver account</button>
  </form>
</div>"""
        return _portal_page("Driver account claim", body)

    @app.get("/register/driver", include_in_schema=False)
    def driver_claim_page() -> Any:
        return _driver_claim_page()

    @app.post("/register/driver", include_in_schema=False)
    def driver_claim_submit(reference: str = Form(...), phone: str = Form(...),
                            email: str = Form(...), password: str = Form(...)) -> Any:
        email = email.strip().lower()
        if len(password) < 8:
            return _driver_claim_page("Password must be at least 8 characters.")
        signup = store.find_signup_by_reference(reference.strip().upper())
        if signup is None or not signup.get("driver_id"):
            return _driver_claim_page("Reference not recognised — check your sign-up reference.")
        driver = store.get_driver(signup["driver_id"])
        if driver is None or _normalise_phone(phone) != _normalise_phone(driver.get("phone") or ""):
            return _driver_claim_page("Mobile number does not match this reference.")
        if store.find_account_by_email(email) is not None:
            return _driver_claim_page("An account with that email already exists — log in instead.")
        if store.find_account_by_user_id(driver["id"]) is not None:
            return _driver_claim_page("This operator record already has an account — log in instead.")
        account = store.create_account({
            "id": _new_id(), "email": email, "phone": driver.get("phone"),
            "name": driver.get("name"), "password_hash": hash_password(password),
            "role": "driver", "user_id": driver["id"],
            "created_at": _now_iso(), "updated_at": _now_iso(),
        })
        return _set_session(RedirectResponse("/driver", status_code=303), account)

    # -- customer dashboard ---------------------------------------------------
    @app.get("/account", include_in_schema=False)
    def customer_dashboard(account: dict[str, Any] = Depends(require_customer)) -> Any:
        jobs, _total = store.list_jobs(customer_id=account["user_id"], limit=100)
        areas = {a["id"]: a["name"] for a in store.list_service_areas()}
        rows = []
        for job in jobs:
            quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
            price = gbp(int(quote["total_pence"])) if quote else "—"
            payments = store.list_payments(job["id"])
            captured = [p for p in payments if p.get("status") in ("captured", "partially_refunded")]
            if captured:
                price += f" (paid {gbp(int(captured[-1]['amount_pence']))})"
            operator = "Not assigned yet"
            checkout_link = ""
            if job.get("driver_id"):
                driver = store.get_driver(job["driver_id"])
                if driver:
                    first = (driver.get("name") or "Operator").split(" ")[0]
                    area = areas.get(driver.get("service_area_id") or "", "")
                    operator = first + (f" · {area}" if area else "")
            else:
                for ev in store.list_events(job["id"]):
                    meta = _event_meta(ev)
                    if meta.get("checkout_url"):
                        checkout_link = (f' <a href="{_esc(meta["checkout_url"])}">'
                                         "Complete your card hold</a>")
            rows.append(
                f"<tr><td>{_esc(job.get('created_at', '')[:10])}</td>"
                f"<td>{_esc(job.get('pickup_location'))} → {_esc(job.get('dropoff_location'))}</td>"
                f"<td><span class='badge'>{_esc(job.get('status'))}</span></td>"
                f"<td>{_esc(price)}</td><td>{_esc(operator)}{checkout_link}</td></tr>")
        body = f"""
<div class="card"><h2 style="margin-top:0">Your bookings</h2>
<p><a href="/request-rescue">Request a new rescue</a></p>
<table><tr><th>Date</th><th>Journey</th><th>Status</th><th>Price</th><th>Operator</th></tr>
{''.join(rows) if rows else '<tr><td colspan="5">No bookings yet.</td></tr>'}</table>
<p class="hint">Operator details are limited to a first name and area until dispatch
confirms your job — that is deliberate, for everyone's safety.</p></div>
{CHAT_PANEL_HTML}"""
        return _portal_page("My bookings", body, account)

    # -- driver dashboard -------------------------------------------------------
    @app.get("/driver", include_in_schema=False)
    def driver_dashboard(account: dict[str, Any] = Depends(require_driver)) -> Any:
        driver = store.get_driver(account["user_id"])
        if driver is None:
            return _portal_page("Driver dashboard",
                                '<div class="card">Your driver record could not be found.</div>', account)
        reference = _driver_reference(store, driver["id"])
        docs = store.list_driver_documents(driver["id"])
        doc_types = {d["doc_type"] for d in docs}
        evaluation = evaluate_operator(store, driver["id"])
        status = driver.get("verification_status")
        if status == "approved":
            status_card = ('<div class="okbox">You are checked and approved. Keep your '
                           "documents in date — approval suspends automatically while "
                           "any document is expired or unchecked.</div>")
        elif evaluation["blockers"]:
            status_card = ('<div class="errbox"><strong>Not approved yet — exactly what '
                           "is missing:</strong><br>" + "<br>".join(_esc(b) for b in evaluation["blockers"])
                           + f'<br><a href="/operator-documents?ref={_esc(reference or "")}">Upload documents</a></div>')
        else:
            status_card = (f'<div class="card">Verification status: <span class="badge">{_esc(status)}</span> '
                           "Your documents are on file; automated checks run on every upload.</div>")
        vehicles = driver.get("vehicles") or []
        vehicle = vehicles[0] if vehicles else {}
        doc_rows = (
            f"<tr><td>Driving licence</td><td>{'<span class=\"badge done\">on file</span>' if 'driving_licence' in doc_types else '<span class=\"badge bad\">missing</span>'}</td><td>{_expiry_html(driver.get('licence_expiry'))}</td></tr>"
            f"<tr><td>Hire-and-reward insurance</td><td>{'<span class=\"badge done\">on file</span>' if 'insurance_certificate' in doc_types else '<span class=\"badge bad\">missing</span>'}</td><td>{_expiry_html(vehicle.get('insurance_expiry'))}</td></tr>"
            f"<tr><td>MOT (optional)</td><td>{'<span class=\"badge done\">on file</span>' if 'mot_certificate' in doc_types else '<span class=\"badge\">not uploaded</span>'}</td><td>{_expiry_html(vehicle.get('mot_expiry'))}</td></tr>")
        jobs, _total = store.list_jobs(driver_id=driver["id"], limit=100)
        job_rows = []
        for job in jobs:
            allowed = list(TRANSITIONS.get(job["status"], ()))
            if job["status"] not in TERMINAL_STATUSES:
                allowed.append("cancelled")
            actions = "".join(
                f'<form class="inline" method="post" action="/driver/jobs/{job["id"]}/status">'
                f'<input type="hidden" name="status" value="{s}">'
                f'<button type="submit">{_esc(s.replace("_", " "))}</button></form> '
                for s in allowed)
            offers = [o for o in store.list_offers(job["id"])
                      if o["driver_id"] == driver["id"] and o["status"] == "offered"]
            for offer in offers:
                actions += (f'<form class="inline" method="post" action="/driver/offers/{offer["id"]}/respond">'
                            '<input type="hidden" name="accept" value="1"><button type="submit">Accept job offer</button></form> '
                            f'<form class="inline" method="post" action="/driver/offers/{offer["id"]}/respond">'
                            '<input type="hidden" name="accept" value="0"><button class="ghost" type="submit">Decline</button></form>')
            from urllib.parse import quote_plus as _qp
            _nav = ""
            if job["status"] in ("assigned", "en_route_pickup"):
                _dest = (f"{job['pickup_lat']},{job['pickup_lng']}" if job.get("pickup_lat") is not None
                         else (job.get("pickup_postcode") or job.get("pickup_location") or ""))
                if _dest:
                    _lbl = "Pickup \u2014 " + str(job.get("pickup_location") or "")
                    _nav = (f'<a href="/navigate?to={_qp(str(_dest))}&label={_qp(_lbl)}">'
                            '<button type="button">\U0001F9ED Navigate to pickup</button></a> ')
            elif job["status"] in ("arrived_pickup", "loaded", "en_route_dropoff"):
                _dest = (f"{job['dropoff_lat']},{job['dropoff_lng']}" if job.get("dropoff_lat") is not None
                         else (job.get("dropoff_postcode") or job.get("dropoff_location") or ""))
                if _dest:
                    _lbl = "Drop-off \u2014 " + str(job.get("dropoff_location") or "")
                    _nav = (f'<a href="/navigate?to={_qp(str(_dest))}&label={_qp(_lbl)}">'
                            '<button type="button">\U0001F9ED Navigate to drop-off</button></a> ')
            actions = _nav + actions
            quote = store.get_quote(job["quote_id"]) if job.get("quote_id") else None
            price = gbp(int(quote["total_pence"])) if quote else "—"
            job_rows.append(
                f"<tr><td>{_esc(job.get('created_at', '')[:10])}</td>"
                f"<td>{_esc(job.get('pickup_location'))} → {_esc(job.get('dropoff_location'))}</td>"
                f"<td><span class='badge'>{_esc(job.get('status'))}</span></td><td>{_esc(price)}</td>"
                f"<td>{actions}</td></tr>")
        job_ids = {j["id"] for j in jobs}
        captured = [p for p in store.all_payments()
                    if p.get("job_id") in job_ids and p.get("status") in ("captured", "partially_refunded")]
        earned = sum(int(p.get("driver_payout_pence") or 0) for p in captured)
        notifications = store.list_notifications(driver["id"])
        notif_html = "".join(
            f'<div class="okbox">{_esc(n.get("created_at", "")[:10])} — {_esc(n.get("message"))}</div>'
            for n in notifications[:5])
        store.mark_notifications_read(driver["id"])
        online = bool(driver.get("is_online"))
        body = f"""
{status_card}
<div class="card"><h2 style="margin-top:0">{_esc(driver.get('name'))} · {_esc(reference or '')}</h2>
<p>Verification status: <span class="badge">{_esc(status)}</span> ·
Availability: <strong>{'online' if online else 'offline'}</strong></p>
<form class="inline" method="post" action="/driver/online">
<input type="hidden" name="is_online" value="{'0' if online else '1'}">
<button type="submit">{'Go offline' if online else 'Go online'}</button></form>
<p class="hint">Going online makes you eligible for automatic dispatch. For live
jobs, also share your location on the <a href="/app">home page</a> panel
"Operator: share my live location" with your reference {_esc(reference or '')} —
dispatch matches the nearest approved, online operator.</p></div>
<div class="card"><h2 style="margin-top:0">Your documents</h2>
<table><tr><th>Document</th><th>On file</th><th>Expiry</th></tr>{doc_rows}</table>
<p class="hint"><a href="/operator-documents?ref={_esc(reference or '')}">Upload or replace a document</a></p></div>
{notif_html}
<div class="card"><h2 style="margin-top:0">Your jobs &amp; earnings</h2>
<p>Completed jobs: <strong>{_esc(driver.get('jobs_completed', 0))}</strong> ·
Captured earnings (your 75% share): <strong>{gbp(earned)}</strong></p>
<table><tr><th>Date</th><th>Journey</th><th>Status</th><th>Price</th><th>Actions</th></tr>
{''.join(job_rows) if job_rows else '<tr><td colspan="5">No jobs assigned yet.</td></tr>'}</table></div>
{CHAT_PANEL_HTML}"""
        return _portal_page("Driver dashboard", body, account)

    @app.post("/driver/jobs/{job_id}/status", include_in_schema=False)
    def driver_job_status(job_id: str, status: str = Form(...),
                          account: dict[str, Any] = Depends(require_driver)) -> Any:
        job = store.get_job(job_id)
        if job is None or job.get("driver_id") != account["user_id"]:
            raise HTTPException(status_code=404, detail="job not found")
        patch_job(job_id, JobPatch(status=status))
        return RedirectResponse("/driver", status_code=303)

    @app.post("/driver/online", include_in_schema=False)
    def driver_online(is_online: str = Form(...),
                      account: dict[str, Any] = Depends(require_driver)) -> Any:
        patch_driver(account["user_id"], DriverPatch(is_online=is_online == "1"))
        return RedirectResponse("/driver", status_code=303)

    @app.post("/driver/offers/{offer_id}/respond", include_in_schema=False)
    def driver_offer_respond(offer_id: str, accept: str = Form(...),
                             account: dict[str, Any] = Depends(require_driver)) -> Any:
        offer = store.get_offer(offer_id)
        if offer is None or offer.get("driver_id") != account["user_id"]:
            raise HTTPException(status_code=404, detail="offer not found")
        respond_to_offer(store, offer_id, accept == "1")
        return RedirectResponse("/driver", status_code=303)

    # -- staff dashboard: health / exceptions / audit / legal ----------------
    @app.get("/staff", include_in_schema=False)
    def staff_dashboard(account: dict[str, Any] = Depends(require_staff)) -> Any:
        headline = stats()
        open_items = store.list_staff_queue(status="open")
        by_kind: dict[str, int] = {}
        for item in open_items:
            by_kind[item.get("kind") or "?"] = by_kind.get(item.get("kind") or "?", 0) + 1
        exception_rows = "".join(
            f"<tr><td>{_esc(i.get('created_at', '')[:16].replace('T', ' '))}</td>"
            f"<td><span class='badge'>{_esc(i.get('kind'))}</span></td><td>{_esc(i.get('reason'))}</td>"
            f'<td><form class="inline" method="post" action="/staff/queue/{i["id"]}/resolve">'
            '<button type="submit">Mark handled</button></form></td></tr>'
            for i in open_items)
        checks = store.list_verification_checks(limit=40)
        audit_rows = "".join(
            f"<tr><td>{_esc(c.get('created_at', '')[:16].replace('T', ' '))}</td>"
            f"<td>{_esc(c.get('reference') or '')}</td>"
            f"<td><span class='badge'>checked — {_esc(c.get('outcome'))}</span></td>"
            f"<td>{_esc('; '.join(c.get('blockers') or []) or '—')}</td>"
            f"<td>{_esc('; '.join(c.get('ambiguities') or []) or '—')}</td>"
            f"<td>{_esc(c.get('trigger'))}</td></tr>"
            for c in checks)
        signups, _t = store.list_operator_signups(limit=100)
        operator_rows = []
        for s in signups:
            driver = store.get_driver(s["driver_id"]) if s.get("driver_id") else None
            if driver is None:
                continue
            current = driver.get("verification_status")
            buttons = "".join(
                f'<form class="inline" method="post" action="/staff/drivers/{driver["id"]}/verification">'
                f'<input type="hidden" name="verification_status" value="{v}">'
                f'<button type="submit">{v}</button></form> '
                for v in ("approved", "suspended", "rejected") if v != current)
            operator_rows.append(
                f"<tr><td>{_esc(s.get('reference'))}</td><td>{_esc(driver.get('name'))}</td>"
                f"<td><span class='badge'>{_esc(current)}</span></td>"
                f"<td>{'online' if driver.get('is_online') else 'offline'}</td><td>{buttons}</td></tr>")
        jobs, _jt = store.list_jobs(limit=25)
        job_rows = "".join(
            f"<tr><td>{_esc(j.get('created_at', '')[:10])}</td>"
            f"<td>{_esc(j.get('pickup_location'))} → {_esc(j.get('dropoff_location'))}</td>"
            f"<td><span class='badge'>{_esc(j.get('status'))}</span></td></tr>"
            for j in jobs)
        legal = store.list_legal_entries()
        escalated = [e for e in legal if e.get("escalate_to_mario") and e.get("status") != "closed"]
        legal_rows = "".join(
            f"<tr><td>{_esc(e.get('received_at', '')[:10])}</td><td><span class='badge'>{_esc(e.get('kind'))}</span></td>"
            f"<td>{_esc(e.get('title'))}<br><span class='hint'>{_esc(e.get('details'))} "
            f"· ref {_esc(e.get('reference') or '—')} · by {_esc(e.get('raised_by') or '—')}</span></td>"
            f"<td>{_esc(e.get('deadline') or '—')}</td><td>{_esc(e.get('status'))}</td>"
            f"<td>{'⚠ Mario/solicitor' if e.get('escalate_to_mario') else ''}</td>"
            f'<td><form method="post" action="/staff/legal/{e["id"]}">'
            '<select name="status">'
            + "".join(f'<option value="{v}"{" selected" if e.get("status") == v else ""}>{v}</option>'
                      for v in ("open", "in_progress", "escalated", "closed"))
            + '</select><input name="notes" placeholder="Notes" value="' + _esc(e.get("notes") or "") + '">'
            '<label style="font-weight:400"><input type="checkbox" name="escalate" value="1" style="width:auto"'
            + (" checked" if e.get("escalate_to_mario") else "") + '> Needs Mario / solicitor</label>'
            '<button type="submit">Update</button></form></td></tr>'
            for e in legal)
        kinds = "".join(f"<option value='{k}'>{k}</option>"
                        for k in ("complaint", "claim", "dsar", "dispute", "other"))
        body = f"""
<div class="card"><h2 style="margin-top:0">Platform health</h2>
<p>Jobs: <strong>{headline['jobs_total']}</strong> ({headline['jobs_completed']} completed,
{headline['jobs_cancelled']} cancelled) · Operators: <strong>{headline['drivers_total']}</strong>
({headline['drivers_approved']} checked and approved, {headline['drivers_online']} online) ·
Captured revenue: <strong>{headline['gross_revenue_gbp']}</strong> ·
Operator payouts: {headline['driver_payouts_gbp']} · Platform fees: {headline['platform_fees_gbp']}</p>
<p>Open exceptions by kind: <strong>{_esc(', '.join(f'{k} × {v}' for k, v in sorted(by_kind.items())) or 'none')}</strong></p>
<p class="hint">Routine approvals, dispatch and suspensions are automated and never
wait here. This view is for things about to go wrong and for legal items only.</p></div>
<div class="card"><h2 style="margin-top:0">Exceptions</h2>
<table><tr><th>When</th><th>Kind</th><th>Reason</th><th></th></tr>
{exception_rows if exception_rows else '<tr><td colspan="4">No open exceptions.</td></tr>'}</table></div>
<div class="card"><h2 style="margin-top:0">Legal log</h2>
{f'<div class="errbox">{len(escalated)} item(s) flagged as needing Mario or a regulated solicitor.</div>' if escalated else ''}
<table><tr><th>Received</th><th>Kind</th><th>Item</th><th>Deadline</th><th>Status</th><th>Escalation</th><th>Update</th></tr>
{legal_rows if legal_rows else '<tr><td colspan="7">Nothing in the legal log.</td></tr>'}</table>
<h3>Add a legal-log entry</h3>
<form method="post" action="/staff/legal">
<label>Kind</label><select name="kind">{kinds}</select>
<label>Title</label><input name="title" required>
<label>Details</label><textarea name="details" rows="3"></textarea>
<label>Raised by</label><input name="raised_by">
<label>Linked reference (job RNJ-… / operator RN-…)</label><input name="reference">
<label>Deadline (blank = automatic: DSAR +1 month, complaint +8 weeks, else +28 days)</label>
<input name="deadline" placeholder="YYYY-MM-DD">
<label style="font-weight:400"><input type="checkbox" name="escalate" value="1" style="width:auto"> Needs Mario / regulated solicitor</label>
<button type="submit">Add to legal log</button></form>
<p class="hint">Housekeeping rule: complaints, claims, DSARs and disputes are worked
from this log. Only items needing a regulated solicitor or Mario's own signature
are escalated to him — everything else is handled inside the platform's records.</p></div>
<div class="card"><h2 style="margin-top:0">Verification audit trail</h2>
<p class="hint">Every automated check, with the values and wording found. Approvals are
"checked and approved" with the check date — never "verified/guaranteed".
Manual override is on the operators table below (monitoring, not a queue).</p>
<table><tr><th>When</th><th>Operator</th><th>Outcome</th><th>Blockers</th><th>Ambiguities (approved under full-auto policy)</th><th>Trigger</th></tr>
{audit_rows if audit_rows else '<tr><td colspan="6">No checks recorded yet.</td></tr>'}</table></div>
<div class="card"><h2 style="margin-top:0">Operators (manual override)</h2>
<table><tr><th>Ref</th><th>Name</th><th>Status</th><th>Availability</th><th>Override</th></tr>
{''.join(operator_rows) if operator_rows else '<tr><td colspan="5">No operators yet.</td></tr>'}</table></div>
<div class="card"><h2 style="margin-top:0">Latest jobs</h2>
<table><tr><th>Date</th><th>Journey</th><th>Status</th></tr>
{job_rows if job_rows else '<tr><td colspan="3">No jobs yet.</td></tr>'}</table></div>
{CHAT_PANEL_HTML}"""
        return _portal_page("Staff dashboard", body, account)

    @app.post("/staff/queue/{item_id}/resolve", include_in_schema=False)
    def staff_queue_resolve(item_id: str,
                            account: dict[str, Any] = Depends(require_staff)) -> Any:
        store.resolve_staff_item(item_id)
        return RedirectResponse("/staff", status_code=303)

    @app.post("/staff/drivers/{driver_id}/verification", include_in_schema=False)
    def staff_driver_verification(driver_id: str, verification_status: str = Form(...),
                                  account: dict[str, Any] = Depends(require_staff)) -> Any:
        # Manual override — goes through exactly the same logic as PATCH /drivers/{id}.
        patch_driver(driver_id, DriverPatch(verification_status=verification_status))
        return RedirectResponse("/staff", status_code=303)

    @app.post("/staff/legal", include_in_schema=False)
    def staff_legal_add(kind: str = Form(...), title: str = Form(...),
                        details: str = Form(""), raised_by: str = Form(""),
                        reference: str = Form(""), deadline: str = Form(""),
                        escalate: str = Form(""),
                        account: dict[str, Any] = Depends(require_staff)) -> Any:
        entry = open_legal_record(
            store, kind=kind if kind in ("complaint", "claim", "dsar", "dispute") else "other",
            title=title, details=details, name=raised_by or None,
            reference=reference or None, escalate=escalate == "1")
        if deadline.strip():
            store.update_legal_entry(entry["id"], {"deadline": deadline.strip()})
        return RedirectResponse("/staff", status_code=303)

    @app.post("/staff/legal/{entry_id}", include_in_schema=False)
    def staff_legal_update(entry_id: str, status: str = Form(...),
                           notes: str = Form(""), escalate: str = Form(""),
                           account: dict[str, Any] = Depends(require_staff)) -> Any:
        store.update_legal_entry(entry_id, {
            "status": status, "notes": notes, "escalate_to_mario": escalate == "1"})
        return RedirectResponse("/staff", status_code=303)

    # -- dispatch: operator offer responses ------------------------------------
    @app.post("/api/v1/job-offers/{offer_id}/respond", tags=["drivers"])
    def job_offer_respond(offer_id: str, body: OfferRespondIn,
                          request: Request) -> dict[str, Any]:
        offer = store.get_offer(offer_id)
        if offer is None:
            raise HTTPException(status_code=404, detail="offer not found")
        account = _session_account(request)
        if not (account and account.get("role") == "driver"
                and account.get("user_id") == offer["driver_id"]):
            signup = _verified_signup(body.operator_reference.strip().upper(), body.phone)
            if signup.get("driver_id") != offer["driver_id"]:
                raise HTTPException(status_code=403, detail="this offer belongs to another operator")
        try:
            return respond_to_offer(store, offer_id, body.accept)
        except NotFoundError:
            raise HTTPException(status_code=404, detail="offer not found")
        except ConflictError as exc:
            raise HTTPException(status_code=409, detail=str(exc))

    # -- automation admin (cron-callable) ---------------------------------------
    @app.post("/admin/auto-verify", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def admin_auto_verify(body: dict[str, Any] | None = None) -> dict[str, Any]:
        targets: list[str] = []
        if body and body.get("driver_id"):
            targets = [str(body["driver_id"])]
        else:
            drivers, _ = store.list_drivers(limit=500)
            targets = [d["id"] for d in drivers
                       if d.get("verification_status") in ("pending", "suspended")]
        results = [run_auto_verification(store, did, trigger="admin_rerun")
                   for did in targets]
        return {"checked": len(results),
                "outcomes": {o: sum(1 for r in results if r["outcome"] == o)
                             for o in ("approved", "hard_fail", "review")}}

    @app.post("/admin/expiry-sweep", tags=["drivers"], dependencies=[Depends(require_api_key)])
    def admin_expiry_sweep() -> dict[str, Any]:
        return run_expiry_sweep(store)

    @app.post("/admin/dispatch-tick", tags=["jobs"], dependencies=[Depends(require_api_key)])
    def admin_dispatch_tick() -> dict[str, Any]:
        return run_dispatch_tick(store)

    # -- in-platform assistant ---------------------------------------------------
    @app.get("/chat", include_in_schema=False)
    def chat_page(request: Request) -> Any:
        account = _session_account(request)
        return _portal_page("Assistant", CHAT_PANEL_HTML, account)

    @app.post("/chat/message", tags=["chat"])
    def chat_message(body: ChatIn, request: Request) -> dict[str, Any]:
        account = _session_account(request)
        ctx = _chat_context(store, account)
        lowered = body.message.lower()
        # Legal/complaint intakes always run deterministically — they write
        # records and must never be improvised by a model.
        force_deterministic = any(k in lowered for k in _LEGAL_KEYWORDS + _COMPLAINT_KEYWORDS)
        result: Optional[dict[str, str]] = None
        if not force_deterministic and os.environ.get("AI_CHAT_API_KEY"):
            llm_text = llm_chat_reply(store, ctx, body.message)
            if llm_text:
                result = {"reply": llm_text, "intent": "llm"}
        if result is None:
            result = chat_handle(store, ctx, body.message, actions={
                "find_job_by_reference": find_job_by_reference,
                "patch_job": lambda jid, fields: patch_job(jid, JobPatch(**fields)),
            })
        try:
            store.add_chat_message({
                "id": _new_id(), "account_id": (account or {}).get("id"),
                "role": ctx.get("role", "guest"), "reference": ctx.get("reference"),
                "job_id": None, "user_message": body.message,
                "assistant_reply": result["reply"], "intent": result["intent"],
                "created_at": _now_iso(),
            })
        except Exception:
            logger.exception("chat transcript write failed")
        return {"reply": result["reply"], "intent": result["intent"]}

    return app


app = create_app()

if __name__ == "__main__":
    import uvicorn

    uvicorn.run(app, host="0.0.0.0", port=int(os.environ.get("PORT", "8080")))

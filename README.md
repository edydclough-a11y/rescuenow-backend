# Rescue Now backend

FastAPI service for the Rescue Now (Allied Recovery) vehicle-recovery
marketplace: instant fixed-price quotes, job lifecycle, operator registry,
record-only payments and platform stats. Mirrors the SiteShield backend
architecture (X-API-Key auth, Supabase store with SQLite fallback).

## Run locally

```bash
pip install -r requirements.txt
python main.py            # http://localhost:8080  (Swagger UI at /docs)
pytest -q                 # offline test suite (SQLite)
```

With no environment set the API runs in dev mode (no auth, SQLite).
For production set:

| Variable | Value |
| --- | --- |
| `SUPABASE_URL` | `https://auevpwujhrtgjtnemdmp.supabase.co` |
| `SUPABASE_KEY` | the `allied_backend` secret key (Supabase → Settings → API keys) |
| `RESCUENOW_API_KEY` | a long random key; clients send it as `X-API-Key` |
| `RESCUENOW_CORS_ORIGINS` | optional, comma-separated (default `*`) |

## Deploy (Render free tier)

`render.yaml` is ready: Docker runtime, free plan, health path `/`.
Create the service from the GitHub repo, then paste `SUPABASE_KEY` and
`RESCUENOW_API_KEY` in Render → Environment. `SUPABASE_URL` is pre-filled.
Free tier sleeps after ~15 minutes idle (30–60s wake).

## Pricing model

All money is integer pence. The active `pricing_rules` row drives pricing
(seeded "Launch default"):

- Base fee £65, first 5 miles included.
- Per-mile by vehicle class: motorcycle £1.80, car £2.20, SUV/4x4 £2.60,
  van £2.90, motorhome/large £3.40.
- Miles beyond 30 total at a reduced long-distance rate (car £1.60;
  other classes scaled: motorcycle £1.30, SUV £1.90, van £2.10,
  motorhome £2.50).
- Out-of-hours +25% (20:00–06:00 Europe/London; auto-derived from
  `scheduled_at`, or pass `out_of_hours` explicitly).
- Extras are itemised lines (e.g. motorway attendance £35).
- £75 minimum fare (top-up shown as a `minimum_fare_adjustment` extra so
  the quote parts always sum to the total).
- Operator payout 80%, platform fee 20% (rounding keeps payout + fee =
  total exactly).
- £25 cancellation fee once the operator is en route; free before.

Worked examples (car, daytime): 5 miles → £75.00 (minimum fare);
10 miles → £76.00; 17.5 miles → £92.50 (operator £74.00, platform £18.50);
50 miles → £152.00; 20 miles at night with motorway extra → £166.25.

## Endpoints

All endpoints except `GET /` require the `X-API-Key` header when
`RESCUENOW_API_KEY` is set.

### `GET /`
Health: `status`, `service`, `version`, `auth`, `persistence`, `features`.

### `GET /pricing`
Active pricing rule plus included/tier miles and long-distance rates.

### `POST /quotes`
Price a job. Body: `vehicle_class`, `distance_miles` (or pickup/dropoff
lat+lng to estimate road distance), optional `scheduled_at`,
`out_of_hours`, `extras[]`, postcodes/locations, and optional `customer`
(`name`, `phone`, `email`).

- Without `customer`: compute-only, returns the itemised breakdown.
- With `customer`: stores the job (status `quoted`) + quote and returns
  `job_id`, `quote_id`, `customer_id`.

Response quote fields include pence integers and `*_gbp` strings.

### `POST /jobs`
Create or confirm a job (201).

- `{ "job_id": ... }` or `{ "quote_id": ... }` — confirm a quoted job:
  status → `requested`, quote → `accepted`.
- Fresh: `customer` (or `customer_id`), locations, distance/coords,
  `vehicle_class`, `job_type` (`breakdown`/`accident`/`no_start`/
  `transport_move`), `issue_description`, `access_notes`,
  `scheduled_at`. Priced and confirmed in one call.

### `GET /jobs?status=&driver_id=&customer_id=&limit=&offset=`
Paginated list (`items`, `total`, `has_more`, `next_offset`).

### `GET /jobs/{id}`
Job with its quote, payments and event timeline.

### `PATCH /jobs/{id}`
Status transitions and assignment. Lifecycle:

```
quoted -> requested -> searching -> assigned -> en_route_pickup ->
arrived_pickup -> loaded -> en_route_dropoff -> delivered -> completed
searching -> failed_no_driver -> searching
assigned -> searching            (driver drop)
cancelled from any non-terminal state
```

Invalid transitions return 409 with the allowed set. `assigned` requires
`driver_id`. Milestone timestamps (`assigned_at`, `arrived_at`,
`loaded_at`, `delivered_at`, `cancelled_at`) are set automatically.
Cancelling from `en_route_pickup` or later returns
`cancellation_fee_pence: 2500`.

### `POST /jobs/{id}/payment`
Record a payment (201). Body: `amount_pence`, `method` (stored as
provider, default `manual`), `status` (`requires_payment`,
`pre_authorised`, `captured`, `cancelled`, `refunded`,
`partially_refunded`, `failed`), optional `tip_pence`,
`provider_payment_intent_id`. The 80/20 split is computed from the job's
quote. **Record-only — no card data is handled.**

### Operator self-registration (v1.3.0)

- `GET /operator-signup` — public mobile sign-up page (the link Mario sends operators).
- `POST /operator-signups` — public; creates a **pending** driver + vehicle and a
  sign-up log row, returns a reference (`RN-XXXXXX`). Duplicate mobile or vehicle
  registration → 409. Honeypot + consent guard; optional invite code via
  `RESCUENOW_SIGNUP_CODE` env (unset = open link). Nobody is dispatchable until
  Mario verifies documents and approves via `PATCH /drivers/{id}`.
- `GET /operator-signups` — key required; sign-ups enriched with driver summary.
- Supabase: run `migrations/002_operator_signups.sql` once. The endpoint still
  creates the pending driver if the table is missing (`signup_recorded: false`).
- The same endpoint will back the FlutterFlow driver sign-up screen later, so
  web sign-ups and in-app sign-ups land in one place.

### `POST /drivers`
Register an operator (201): `name`, `phone`, `email`,
`licence_categories`, `licence_expiry`, `service_area` (name, e.g.
"Slough & Berkshire") or `service_area_id`, `base_lat`/`base_lng`,
`service_radius_km`, `is_online`, and `vehicles[]` (`vehicle_type`:
`flatbed`/`spec_lift`/`tilt_slide`/`trailer_4x4`/`motorcycle_carrier`/
`other`, `registration`, `has_winch`, `low_clearance_capable`, payload,
MOT/insurance expiries). New operators start `verification_status:
pending`. Note: `base_postcode` is accepted for convenience but the
schema has no column for it — use `service_area` + base coordinates.

### `GET /drivers?verification_status=&is_online=&service_area_id=&vehicle_type=`
Paginated operator list with profiles and vehicles.

### `GET /drivers/{id}` / `PATCH /drivers/{id}`
Fetch one operator; patch `is_online`, `verification_status`,
`service_radius_km`, `service_area_id`, base/current coordinates,
`payouts_enabled`, `is_active`.

### `GET /stats`
Job counts by status, driver counts (total/approved/online), captured
revenue, operator payouts and platform fees (pence + GBP), average
completed-job value.

## Schema notes

- Money is pence everywhere; the deprecated `jobs.price_quote` (pounds)
  is not used.
- `quotes.job_id` is NOT NULL, so a stored quote always has its job.
  Anonymous price checks are compute-only.
- All DB labels are lowercase; the API lifecycle matches the production
  `enforce_job_status_transition` trigger exactly.
- Quote CHECK constraints (total = parts; payout + fee = total) hold by
  construction, including the minimum-fare adjustment line.
- The backend connects with the Supabase secret key, which bypasses RLS;
  the `X-API-Key` gate is the API's access control.

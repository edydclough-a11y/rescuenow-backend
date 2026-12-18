"""Rescue Now backend tests — SQLite store, offline."""

import os
import tempfile
from decimal import Decimal

import pytest
from fastapi.testclient import TestClient

os.environ.pop("SUPABASE_URL", None)
os.environ.pop("SUPABASE_KEY", None)

from main import DEFAULT_PRICING_RULE, SQLiteStore, compute_quote, create_app

API_KEY = "test-key-123"
HEADERS = {"X-API-Key": API_KEY}
CUSTOMER = {"name": "Test Customer", "phone": "07700900001"}


@pytest.fixture()
def client(monkeypatch):
    monkeypatch.setenv("RESCUENOW_API_KEY", API_KEY)
    tmp = tempfile.mkdtemp()
    store = SQLiteStore(os.path.join(tmp, "test.db"))
    with TestClient(create_app(store)) as c:
        yield c


def quote(distance, vehicle_class="car", ooh=False, extras=None):
    return compute_quote(DEFAULT_PRICING_RULE, vehicle_class, Decimal(str(distance)), ooh, extras)


# ---------------------------------------------------------------------------
# Pricing maths
# ---------------------------------------------------------------------------

def test_first_five_miles_included_then_minimum_fare():
    q = quote(5)
    assert q["mileage_pence"] == 0
    assert q["base_fee_pence"] == 7500
    assert q["total_pence"] == 9000  # £90 emergency minimum fare
    assert q["extras"][-1]["label"] == "minimum_fare_adjustment"


def test_ten_mile_car_tow():
    q = quote(10)
    assert q["mileage_pence"] == 5 * 240
    assert q["total_pence"] == 9000  # minimum fare applies
    assert q["driver_payout_pence"] == 6750
    assert q["platform_fee_pence"] == 2250


def test_slough_to_reading_example():
    q = quote(17.5)
    assert q["total_pence"] == 10500
    assert q["driver_payout_pence"] == 7875
    assert q["platform_fee_pence"] == 2625


def test_long_distance_tier_beyond_30_miles():
    q = quote(50)
    # 25 charged miles at £2.40 + 20 at £1.70
    assert q["tier1_miles"] == 25
    assert q["tier2_miles"] == 20
    assert q["mileage_pence"] == 25 * 240 + 20 * 170
    assert q["total_pence"] == 16900


def test_out_of_hours_uplift():
    q = quote(10, ooh=True)
    assert q["uplift_pence"] == 2175  # 25% of £87
    assert q["total_pence"] == 10875


def test_motorway_night_example_from_plan():
    q = quote(20, ooh=True, extras=[{"label": "motorway_attendance", "amount_pence": 3500}])
    assert q["total_pence"] == 18250
    assert q["driver_payout_pence"] == 13688


def test_vehicle_class_rates():
    assert quote(10, "motorcycle")["mileage_pence"] == 5 * 190
    assert quote(10, "suv_4x4")["mileage_pence"] == 5 * 280
    assert quote(10, "van")["mileage_pence"] == 5 * 310
    assert quote(10, "motorhome_large")["mileage_pence"] == 5 * 360


def test_split_always_sums_to_total():
    for distance in (0, 3, 7.3, 29.9, 30, 30.1, 120):
        for ooh in (False, True):
            q = quote(distance, ooh=ooh)
            assert q["driver_payout_pence"] + q["platform_fee_pence"] == q["total_pence"]
            assert q["total_pence"] == (
                q["base_fee_pence"] + q["mileage_pence"] + q["uplift_pence"] + q["extras_pence"]
            )


# ---------------------------------------------------------------------------
# API behaviour
# ---------------------------------------------------------------------------

def test_health(client):
    r = client.get("/")
    assert r.status_code == 200
    body = r.json()
    assert body["status"] == "ok"
    assert body["service"] == "rescuenow"
    assert body["auth"] == "enabled"
    assert body["persistence"] == "sqlite"
    assert r.headers.get("X-Request-ID")


def test_auth_rejection_without_key(client):
    assert client.get("/jobs").status_code == 401
    assert client.get("/jobs", headers={"X-API-Key": "wrong"}).status_code == 401
    assert client.get("/jobs", headers=HEADERS).status_code == 200
    assert client.get("/stats").status_code == 401
    assert client.post("/jobs", json={}).status_code == 401


def test_pricing_is_public(client):
    r = client.get("/pricing")
    assert r.status_code == 200
    assert r.json()["tariffs"]["emergency"]["min_fare_gbp"] == "£90.00"
    assert r.json()["tariffs"]["planned"]["min_fare_gbp"] == "£65.00"


def test_public_compute_only_quote(client):
    # No key: pricing a rescue stores nothing, so it is public.
    r = client.post("/quotes", json={
        "vehicle_type": "car", "distance_miles": 17.5, "out_of_hours": False,
        "pickup_postcode": "SL2 5HG", "dropoff_postcode": "RG1 1AA",
    })
    assert r.status_code == 200
    body = r.json()
    assert body["stored"] is False
    assert body["quote"]["total_pence"] == 10500


def test_public_quote_with_customer_is_not_stored(client):
    r = client.post("/quotes", json={
        "vehicle_class": "car", "distance_miles": 17.5, "out_of_hours": False,
        "pickup_location": "Slough", "dropoff_location": "Reading",
        "customer": CUSTOMER,
    })
    assert r.status_code == 200
    body = r.json()
    assert body["stored"] is False
    assert "job_id" not in body
    # Nothing was written: the job list is still empty.
    jobs = client.get("/jobs", headers=HEADERS).json()
    assert jobs["total"] == 0
    assert jobs["items"] == []


def test_vehicle_type_alias_prices_as_van(client):
    r = client.post("/quotes", json={
        "vehicle_type": "van", "distance_miles": 10, "out_of_hours": False,
    })
    assert r.status_code == 200
    assert r.json()["quote"]["vehicle_class"] == "van"


def test_compute_only_quote(client):
    r = client.post("/quotes", headers=HEADERS, json={
        "vehicle_class": "car", "distance_miles": 17.5, "out_of_hours": False,
    })
    assert r.status_code == 200
    body = r.json()
    assert body["stored"] is False
    assert body["quote"]["total_pence"] == 10500
    assert body["quote"]["total_gbp"] == "£105.00"


def test_quote_from_coordinates(client):
    r = client.post("/quotes", headers=HEADERS, json={
        "pickup_lat": 51.5105, "pickup_lng": -0.595,
        "dropoff_lat": 51.4543, "dropoff_lng": -0.9781,  # Slough -> Reading-ish
        "out_of_hours": False,
    })
    assert r.status_code == 200
    assert r.json()["distance_source"] == "estimated_from_coordinates"
    assert r.json()["quote"]["distance_miles"] > 15


def test_quote_requires_distance_or_coords(client):
    r = client.post("/quotes", headers=HEADERS, json={"vehicle_class": "car"})
    assert r.status_code == 422


def make_job(client, distance=17.5):
    r = client.post("/quotes", headers=HEADERS, json={
        "vehicle_class": "car", "distance_miles": distance, "out_of_hours": False,
        "pickup_location": "Slough", "dropoff_location": "Reading",
        "customer": CUSTOMER,
    })
    assert r.status_code == 200, r.text
    return r.json()


def test_stored_quote_creates_quoted_job(client):
    body = make_job(client)
    assert body["stored"] is True
    assert body["job_status"] == "quoted"
    r = client.get(f"/jobs/{body['job_id']}", headers=HEADERS)
    job = r.json()
    assert job["status"] == "quoted"
    assert job["quote"]["total_pence"] == 10500
    assert job["quote"]["status"] == "draft"


def test_job_confirm_and_full_lifecycle(client):
    body = make_job(client)
    job_id = body["job_id"]
    r = client.post("/jobs", headers=HEADERS, json={"job_id": job_id})
    assert r.status_code == 201
    assert r.json()["status"] == "requested"
    assert r.json()["quote"]["status"] == "accepted"

    driver = register_driver(client)
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "searching"})
    assert r.status_code == 200
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS,
                     json={"status": "assigned", "driver_id": driver["id"]})
    assert r.status_code == 200
    assert r.json()["assigned_at"]
    for status in ("en_route_pickup", "arrived_pickup", "loaded",
                   "en_route_dropoff", "delivered", "completed"):
        r = client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": status})
        assert r.status_code == 200, (status, r.text)
        assert r.json()["status"] == status
    job = client.get(f"/jobs/{job_id}", headers=HEADERS).json()
    assert job["arrived_at"] and job["loaded_at"] and job["delivered_at"]
    assert len(job["events"]) >= 8


def test_invalid_transition_rejected(client):
    body = make_job(client)
    r = client.patch(f"/jobs/{body['job_id']}", headers=HEADERS, json={"status": "completed"})
    assert r.status_code == 409
    r = client.patch(f"/jobs/{body['job_id']}", headers=HEADERS, json={"status": "assigned"})
    assert r.status_code == 409  # quoted -> assigned skips requested/searching


def test_assign_requires_driver(client):
    body = make_job(client)
    client.post("/jobs", headers=HEADERS, json={"job_id": body["job_id"]})
    client.patch(f"/jobs/{body['job_id']}", headers=HEADERS, json={"status": "searching"})
    r = client.patch(f"/jobs/{body['job_id']}", headers=HEADERS, json={"status": "assigned"})
    assert r.status_code == 422


def test_cancellation_fee_only_once_en_route(client):
    # Early cancel: free.
    body = make_job(client)
    r = client.patch(f"/jobs/{body['job_id']}", headers=HEADERS, json={"status": "cancelled"})
    assert r.status_code == 200
    assert r.json()["cancellation_fee_pence"] == 0
    # En-route cancel: £25.
    body = make_job(client)
    job_id = body["job_id"]
    client.post("/jobs", headers=HEADERS, json={"job_id": job_id})
    client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "searching"})
    driver = register_driver(client, phone="07700900077")
    client.patch(f"/jobs/{job_id}", headers=HEADERS,
                 json={"status": "assigned", "driver_id": driver["id"]})
    client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "en_route_pickup"})
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS,
                     json={"status": "cancelled", "cancellation_reason": "customer no-show"})
    assert r.status_code == 200
    assert r.json()["cancellation_fee_pence"] == 2500
    assert r.json()["cancelled_at"]


def test_attended_misdescribed_charges_minimum_fare(client):
    # Operator attends; vehicle materially differs from its description.
    # The £90 emergency minimum is charged as attendance fee, split 75/25.
    body = make_job(client)
    job_id = body["job_id"]
    client.post("/jobs", headers=HEADERS, json={"job_id": job_id})
    client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "searching"})
    driver = register_driver(client, phone="07700900088")
    client.patch(f"/jobs/{job_id}", headers=HEADERS,
                 json={"status": "assigned", "driver_id": driver["id"]})
    client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "en_route_pickup"})
    client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "arrived_pickup"})
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS,
                     json={"status": "attended_misdescribed",
                           "cancellation_reason": "Two wheels missing; cannot load safely"})
    assert r.status_code == 200, r.text
    data = r.json()
    assert data["status"] == "attended_misdescribed"
    assert data["attendance_fee_pence"] == 9000
    assert data["attendance_operator_pence"] == 6750
    assert data["attendance_platform_pence"] == 2250
    # Terminal: no further transitions.
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS, json={"status": "loaded"})
    assert r.status_code == 409


def test_attended_misdescribed_requires_arrival(client):
    body = make_job(client)
    job_id = body["job_id"]
    client.post("/jobs", headers=HEADERS, json={"job_id": job_id})
    r = client.patch(f"/jobs/{job_id}", headers=HEADERS,
                     json={"status": "attended_misdescribed"})
    assert r.status_code == 409


def test_fresh_job_creation(client):
    r = client.post("/jobs", headers=HEADERS, json={
        "customer": CUSTOMER, "vehicle_class": "van", "distance_miles": 10,
        "out_of_hours": False, "pickup_location": "Slough", "dropoff_location": "Windsor",
        "issue_description": "Van non-start, flat battery suspected",
    })
    assert r.status_code == 201, r.text
    job = r.json()
    assert job["status"] == "requested"
    assert job["quote"]["total_pence"] == 7500 + 5 * 310
    assert job["customer_notes"] == "Van non-start, flat battery suspected"


def register_driver(client, phone="07700900002", vehicle_type="flatbed", area="Slough & Berkshire"):
    r = client.post("/drivers", headers=HEADERS, json={
        "name": "Test Operator", "phone": phone, "service_area": area,
        "licence_categories": ["B", "C1"],
        "vehicles": [{
            "vehicle_type": vehicle_type, "registration": f"AB{phone[-2:]} XYZ",
            "has_winch": True, "max_payload_kg": 3500,
        }],
    })
    assert r.status_code == 201, r.text
    return r.json()


def test_driver_registration_and_filters(client):
    driver = register_driver(client)
    assert driver["verification_status"] == "pending"
    assert driver["vehicles"][0]["vehicle_type"] == "flatbed"
    assert driver["vehicles"][0]["has_winch"] is True

    r = client.get("/drivers", headers=HEADERS, params={"vehicle_type": "flatbed"})
    assert r.json()["total"] == 1
    r = client.get("/drivers", headers=HEADERS, params={"vehicle_type": "spec_lift"})
    assert r.json()["total"] == 0
    r = client.get("/drivers", headers=HEADERS, params={"verification_status": "approved"})
    assert r.json()["total"] == 0

    r = client.patch(f"/drivers/{driver['id']}", headers=HEADERS,
                     json={"verification_status": "approved", "is_online": True})
    assert r.status_code == 200
    assert r.json()["verification_status"] == "approved"
    assert r.json()["is_online"] is True
    r = client.get("/drivers", headers=HEADERS, params={"is_online": "true"})
    assert r.json()["total"] == 1


def test_driver_unknown_area_rejected(client):
    r = client.post("/drivers", headers=HEADERS, json={
        "name": "Nowhere Op", "phone": "07700900099", "service_area": "Atlantis",
    })
    assert r.status_code == 422


def test_payment_record_split(client):
    body = make_job(client)
    job_id = body["job_id"]
    r = client.post(f"/jobs/{job_id}/payment", headers=HEADERS, json={
        "amount_pence": 9250, "method": "manual", "status": "captured",
    })
    assert r.status_code == 201, r.text
    payment = r.json()
    assert payment["driver_payout_pence"] == 6938
    assert payment["platform_fee_pence"] == 2312
    assert payment["amount_gbp"] == "£92.50"
    job = client.get(f"/jobs/{job_id}", headers=HEADERS).json()
    assert len(job["payments"]) == 1


def test_stats(client):
    body = make_job(client)
    job_id = body["job_id"]
    client.post(f"/jobs/{job_id}/payment", headers=HEADERS,
                json={"amount_pence": 9250, "status": "captured"})
    make_job(client, distance=10)
    r = client.get("/stats", headers=HEADERS)
    assert r.status_code == 200
    stats = r.json()
    assert stats["jobs_total"] == 2
    assert stats["jobs_by_status"]["quoted"] == 2
    assert stats["gross_revenue_pence"] == 9250
    assert stats["platform_fees_pence"] == 2312
    assert stats["driver_payouts_pence"] == 6938


def test_pricing_endpoint(client):
    r = client.get("/pricing", headers=HEADERS)
    assert r.status_code == 200
    body = r.json()
    assert body["tariffs"]["emergency"]["base_fee_pence"] == 7500
    assert body["long_rate_pence"]["car"] == 160
    assert body["tariffs"]["planned"]["base_fee_pence"] == 5500


SIGNUP = {
    "name": "Test Operator", "phone": "07700 900123", "email": "op@example.co.uk",
    "base_area": "Slough SL2", "service_radius_miles": 30,
    "hours_text": "Mon-Sat 07:00-19:00", "licence_categories": ["B", "C1"],
    "licence_expiry": "2030-01-01", "hire_reward_expiry": "2027-06-30",
    "vehicles_carried_limit_gbp": 50000, "declares_hire_reward": True,
    "vehicle_type": "flatbed", "vehicle_make": "Iveco", "vehicle_model": "Daily",
    "registration": "ab12 cde", "mot_expiry": "2027-03-15", "max_payload_kg": 3500,
    "has_winch": True, "has_jump_pack": True, "motorway_work": True,
    "consent": True, "contract_accepted": True, "contract_signature_name": "Test Operator",
}


def test_operator_signup_creates_pending_driver(client):
    r = client.post("/operator-signups", json=SIGNUP)  # public: no API key
    assert r.status_code == 201, r.text
    body = r.json()
    assert body["status"] == "pending_verification"
    assert body["reference"].startswith("RN-")
    assert body["signup_recorded"] is True
    driver = client.get(f"/drivers/{body['driver_id']}", headers=HEADERS).json()
    assert driver["verification_status"] == "pending"
    assert driver["is_online"] is False
    assert driver["licence_categories"] == ["B", "C1"]
    assert driver["service_radius_km"] == 48
    assert driver["vehicles"][0]["registration"] == "AB12CDE"
    assert driver["vehicles"][0]["insurance_expiry"] == "2027-06-30"


def test_operator_signup_duplicate_phone_rejected(client):
    assert client.post("/operator-signups", json=SIGNUP).status_code == 201
    again = dict(SIGNUP, phone="+447700900123", registration="XY99ZZZ")
    r = client.post("/operator-signups", json=again)
    assert r.status_code == 409


def test_operator_signup_guards(client):
    r = client.post("/operator-signups", json=dict(SIGNUP, consent=False))
    assert r.status_code == 422
    r = client.post("/operator-signups", json=dict(SIGNUP, website="http://spam.example"))
    assert r.status_code == 422
    r = client.post("/operator-signups", json=dict(SIGNUP, hire_reward_expiry="30/06/2027"))
    assert r.status_code == 422


RESCUE = {
    "name": "Test Customer", "phone": "07700 900456", "email": "cust@example.co.uk",
    "request_type": "emergency", "job_type": "breakdown", "vehicle_class": "car",
    "vehicle_registration": "AB12 CDE",
    "pickup_location": "Test Street, Slough", "pickup_postcode": "SL2 5HG",
    "dropoff_location": "Test Garage, Windsor", "dropoff_postcode": "SL4 1AA",
    "distance_miles": 17.5, "issue_description": "Clutch gone", "photo_count": 2, "photo_described": True,
    "rolls_freely": True, "wheels_attached": True,
    "multistorey_or_underground": False, "has_keys": True,
    "accident_damage_affects_loading": False, "consent": True,
    "contract_accepted": True, "contract_signature_name": "Test Customer",
}


def test_rescue_request_creates_requested_job(client):
    r = client.post("/rescue-requests", json=RESCUE)  # public: no API key
    assert r.status_code == 201, r.text
    body = r.json()
    assert body["reference"].startswith("RNJ-")
    assert body["status"] == "requested"
    assert body["quote"]["total_pence"] == 10500
    job = client.get(f"/jobs/{body['job_id']}", headers=HEADERS).json()
    assert job["status"] == "requested"
    assert "Rolls freely: yes" in job["access_notes"]
    assert "Multi-storey/underground: no" in job["access_notes"]


def test_rescue_request_guards(client):
    assert client.post("/rescue-requests", json=dict(RESCUE, consent=False)).status_code == 422
    assert client.post("/rescue-requests", json=dict(RESCUE, website="spam")).status_code == 422
    assert client.post("/rescue-requests", json=dict(RESCUE, request_type="planned")).status_code == 422
    r = client.post("/rescue-requests", json=dict(
        RESCUE, request_type="planned", job_type="transport_move",
        scheduled_at="2026-12-20T10:00:00+00:00", phone="07700 900457"))
    assert r.status_code == 201, r.text
    assert r.json()["request_type"] == "planned"


def test_rescue_request_list_and_page(client):
    client.post("/rescue-requests", json=RESCUE)
    assert client.get("/rescue-requests").status_code == 401
    r = client.get("/rescue-requests", headers=HEADERS)
    assert r.status_code == 200
    item = r.json()["items"][0]
    assert item["reference"].startswith("RNJ-")
    assert item["triage"]["has_keys"] is True
    page = client.get("/request-rescue")
    assert page.status_code == 200
    assert "Request my rescue" in page.text


def test_operator_signup_list_requires_key_and_enriches(client):
    client.post("/operator-signups", json=SIGNUP)
    assert client.get("/operator-signups").status_code == 401
    r = client.get("/operator-signups", headers=HEADERS)
    assert r.status_code == 200
    item = r.json()["items"][0]
    assert item["details"]["vehicles_carried_limit_gbp"] == 50000
    assert item["details"]["kit"]["winch"] is True
    assert item["driver"]["name"] == "Test Operator"
    assert item["driver"]["verification_status"] == "pending"


def test_operator_signup_page_serves_html(client):
    r = client.get("/operator-signup")
    assert r.status_code == 200
    assert "Register as an operator" in r.text
    assert "£67.50 to you" in r.text


# --- operator document upload -------------------------------------------------

def _signup_payload(**over):
    body = {
        "name": "Test Operator", "phone": "07700900123", "base_area": "Slough",
        "registration": "AB12CDE", "declares_hire_reward": True, "consent": True,
        "contract_accepted": True, "contract_signature_name": "Test Operator",
    }
    body.update(over)
    return body


def test_document_upload_flow(client):
    r = client.post("/operator-signups", json=_signup_payload())
    assert r.status_code == 201, r.text
    ref = r.json()["reference"]
    assert r.json()["documents_url"] == "/operator-documents"
    # wrong phone rejected
    bad = client.post("/operator-documents", data={
        "reference": ref, "phone": "07700900999", "doc_type": "driving_licence"},
        files={"file": ("lic.jpg", b"fakejpg", "image/jpeg")})
    assert bad.status_code == 403
    # bad type rejected
    bad2 = client.post("/operator-documents", data={
        "reference": ref, "phone": "07700900123", "doc_type": "driving_licence"},
        files={"file": ("lic.txt", b"text", "text/plain")})
    assert bad2.status_code == 415
    ok = client.post("/operator-documents", data={
        "reference": ref, "phone": "07700 900123", "doc_type": "driving_licence"},
        files={"file": ("lic.jpg", b"fakejpg", "image/jpeg")})
    assert ok.status_code == 201, ok.text
    st = client.get("/operator-documents/status", params={"reference": ref, "phone": "07700900123"})
    assert st.status_code == 200
    assert [d["doc_type"] for d in st.json()["documents"]] == ["driving_licence"]
    admin = client.get(f"/operator-signups/{ref}/documents", headers=HEADERS)
    assert admin.status_code == 200
    assert admin.json()["documents"][0]["doc_type"] == "driving_licence"
    page = client.get("/operator-documents")
    assert page.status_code == 200 and "Upload your documents" in page.text


def test_home_page_tabs_and_tools(client):
    page = client.get("/app")
    assert page.status_code == 200
    for marker in ("Instant fixed-price quote", "Coverage checker", "Payload checker",
                   "Operator earnings calculator", "Broken down? Do this first",
                   "UK-wide", "England, Scotland, Wales and Northern Ireland",
                   "/request-rescue", "/operator-signup"):
        assert marker in page.text, marker
    assert "launch patch" not in page.text.lower()
    assert "Outside current coverage" not in page.text
    # coverage checker accepts UK postcodes nationwide, honest availability
    for pc in ("SL1", "M1", "EH1", "CF10"):
        assert pc in page.text
    assert "never promise a truck where none is verified" in page.text
    assert "setView([54.5,-3.5],6)" in page.text  # live map defaults to UK view


def test_uk_wide_copy_and_area_labels(client):
    for path in ("/request-rescue", "/operator-signup", "/terms"):
        page = client.get(path)
        assert page.status_code == 200
        assert "UK" in page.text
        assert "launch patch" not in page.text.lower()
    assert "England, Scotland, Wales and Northern Ireland" in client.get("/terms").text
    import main as _m
    assert _m._area_label(51.510, -0.595) == "Slough area"
    import main as _m
    assert _m._area_label(53.481, -2.243) == "Manchester area"
    import main as _m
    assert _m._area_label(55.953, -3.188) == "Edinburgh area"
    import main as _m
    assert _m._area_label(51.481, -3.179) == "Cardiff area"
    import main as _m
    assert _m._area_label(54.597, -5.930) == "Belfast area"


def test_root_html_for_browsers_json_for_api(client):
    html = client.get("/", headers={"Accept": "text/html"})
    assert html.status_code == 200 and "RESCUE" in html.text
    api = client.get("/")
    assert api.json()["status"] == "ok"


# --- mandatory photo description -------------------------------------------
import base64 as _b64
import main as _main

_PHOTO = {"mime_type": "image/jpeg",
          "data_base64": _b64.b64encode(b"\xff\xd8\xff" + b"x" * 200).decode()}


def test_photo_describe_mocked_vision(client, monkeypatch):
    monkeypatch.setattr(_main, "call_gemini_photo_describe", lambda photos, ctx: _main.PhotoDescribeOut(
        vehicle_identification="Blue Ford Focus hatchback", registration_visible="AB12 CDE",
        damage_description="Front bumper cracked", event_description="On a residential street",
        safety_notes="Safe position", suggested_description="Blue Ford Focus AB12 CDE, front bumper cracked, on a residential street.",
        confidence="high", uncertainties=["Cause of breakdown not visible"]))
    r = client.post("/api/v1/photo-describe", json={"photos": [_PHOTO]})
    assert r.status_code == 200, r.text
    assert r.json()["registration_visible"] == "AB12 CDE"
    assert "Ford Focus" in r.json()["suggested_description"]


def test_photo_describe_validation_and_no_key(client, monkeypatch):
    monkeypatch.delenv("GEMINI_API_KEY", raising=False)
    assert client.post("/api/v1/photo-describe", json={"photos": []}).status_code == 422
    assert client.post("/api/v1/photo-describe",
                       json={"photos": [dict(_PHOTO, mime_type="text/plain")]}).status_code == 422
    r = client.post("/api/v1/photo-describe", json={"photos": [_PHOTO]})
    assert r.status_code == 503
    assert r.json()["detail"]["error"] == "photo_ai_unavailable"


def test_rescue_request_photo_mandatory(client):
    r = client.post("/rescue-requests", json=dict(RESCUE, photo_count=0, phone="07700 900458"))
    assert r.status_code == 422
    assert "photo" in r.json()["detail"]
    page = client.get("/request-rescue")
    for marker in ("Photo of your vehicle — required", "Describe my vehicle from photo",
                   "photo_count", "capture=\"environment\""):
        assert marker in page.text, marker


def test_photo_describe_model_fallback_on_404(client, monkeypatch):
    import httpx as _httpx
    monkeypatch.setenv("GEMINI_API_KEY", "test-key-not-real")
    monkeypatch.delenv("GEMINI_MODEL", raising=False)
    calls = []
    good = {"candidates": [{"content": {"parts": [{"text": _main.json.dumps({
        "vehicle_identification": "Red van", "registration_visible": None,
        "damage_description": "", "event_description": "Car park",
        "safety_notes": "", "suggested_description": "Red van in a car park.",
        "confidence": "medium", "uncertainties": []})}]}}]}

    def fake_post(url, headers=None, json=None, timeout=None):
        calls.append(url)
        req = _httpx.Request("POST", url)
        if "gemini-2.5-flash" in url:
            return _httpx.Response(404, request=req, json={"error": {"message": "not found"}})
        return _httpx.Response(200, request=req, json=good)

    monkeypatch.setattr(_httpx, "post", fake_post)
    r = client.post("/api/v1/photo-describe", json={"photos": [_PHOTO]})
    assert r.status_code == 200, r.text
    assert r.json()["suggested_description"] == "Red van in a car park."
    assert "gemini-2.5-flash" in calls[0] and "gemini-2.0-flash" in calls[1]


def test_planned_tariff_cheaper_than_emergency(client):
    e = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False, "tariff": "emergency"}).json()["quote"]
    pl = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                      "out_of_hours": False, "tariff": "planned"}).json()["quote"]
    assert e["total_pence"] == 9180 and e["driver_payout_pence"] == 6885
    assert pl["total_pence"] == 6865 and pl["driver_payout_pence"] == 5149
    assert pl["total_pence"] < e["total_pence"]
    assert client.post("/quotes", json={"tariff": "bogus", "distance_miles": 5}).status_code == 422


def test_operator_pages_bare_legal_minimum(client):
    html = client.get("/operator-signup").text
    assert "bare legal minimum" in html and "No PAS 43" in html
    assert "planned moves" in html and "operator licence" in html
    docs = client.get("/operator-documents").text
    assert "legal minimum" in docs


def test_terms_page_liability_and_taxes(client):
    r = client.get("/terms")
    assert r.status_code == 200
    html = r.text
    for marker in ("booking, introduction and dispatch platform only",
                   "directly between the customer and the operator",
                   "their own taxes", "income tax, National Insurance, VAT",
                   "75% to the operator, 25% platform fee",
                   "£90 minimum", "£65 minimum",
                   "between the customer and the operator directly",
                   "maximum extent permitted by law",
                   "death or personal injury caused by negligence"):
        assert marker in html, marker
    # acceptance checkboxes link the terms on both flows
    assert '/terms' in client.get("/request-rescue").text
    assert "my own taxes" in client.get("/operator-signup").text
    home = client.get("/", headers={"Accept": "text/html"}).text
    assert "Who is liable if my vehicle is damaged?" in home
    assert "Who pays tax on a job?" in home


# --- live map + navigation ---------------------------------------------------
def test_operator_location_approx_public_exact_dispatch(client):
    _main._operator_locations.clear()
    r = client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST01", "lat": 51.51053, "lng": -0.59504,
        "heading": 90, "speed_mph": 12, "status": "available"})
    assert r.status_code == 200, r.text
    pub = client.get("/api/v1/operators-live").json()
    assert pub["count"] == 1 and pub["by_area"] == {"Slough area": 1}
    op = pub["operators"][0]
    # snapped to ~1km grid centre, not the exact fix; no identity fields
    assert op["approx_lat"] == 51.515 and op["approx_lng"] == -0.5925
    assert set(op) == {"approx_lat", "approx_lng", "area", "status"}
    assert "RN-TEST01" not in str(pub)
    # exact feed needs the dispatch key
    assert client.get("/api/v1/operators-live/exact").status_code == 401
    exact = client.get("/api/v1/operators-live/exact", headers=HEADERS).json()
    assert exact["operators"][0]["lat"] == 51.51053
    assert exact["operators"][0]["operator_reference"] == "RN-TEST01"
    # stop sharing removes immediately
    r = client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST01", "sharing": False})
    assert r.json()["sharing"] is False
    assert client.get("/api/v1/operators-live").json()["count"] == 0


def test_operator_location_validation_and_stale_ttl(client):
    _main._operator_locations.clear()
    assert client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST02", "lat": 91, "lng": 0}).status_code == 422
    assert client.post("/api/v1/operator-location", json={
        "operator_reference": "bogus", "lat": 51.5, "lng": -0.59}).status_code == 422
    assert client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST02"}).status_code == 422
    assert client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST02", "lat": 51.5, "lng": -0.59,
        "status": "sleeping"}).status_code == 422
    client.post("/api/v1/operator-location", json={
        "operator_reference": "RN-TEST02", "lat": 51.5105, "lng": -0.595})
    assert client.get("/api/v1/operators-live").json()["count"] == 1
    # age it past the 10-minute TTL -> pruned from both feeds
    _main._operator_locations["RN-TEST02"]["updated_at_epoch"] -= 601
    pub = client.get("/api/v1/operators-live").json()
    assert pub["count"] == 0 and "coverage building" in pub["empty_message"]
    _main._operator_locations.clear()


def test_live_map_and_navigate_pages(client):
    home = client.get("/app").text
    for marker in ("Live map", "Operators live across the UK", "operators joining",
                   "coverage building", "leaflet", "OpenStreetMap contributors",
                   "share my live location", "every 20 seconds", "/navigate",
                   "approximate"):
        assert marker.lower() in home.lower(), marker
    nav = client.get("/navigate")
    assert nav.status_code == 200
    for marker in ("Driver navigation", "router.project-osrm.org",
                   "nominatim.openstreetmap.org", "overpass-api.de",
                   "speed_camera", "maxspeed", "watchPosition",
                   "mph (GPS)", "ETA remaining", "miles remaining",
                   "obey the actual signs", "incomplete or out of date",
                   "Recalculate route", "Turns"):
        assert marker in nav.text, marker


def test_client_operator_contract_flow(client):
    # public template
    page = client.get("/contract")
    assert page.status_code == 200
    for marker in ("Client–Operator Recovery Contract", "not a party",
                   "75%", "£90", "£65", "England and Wales",
                   "electronic signature", "hire-and-reward"):
        assert marker in page.text, marker
    # client must e-sign to request
    assert client.post("/rescue-requests", json=dict(
        RESCUE, contract_accepted=False)).status_code == 422
    assert client.post("/rescue-requests", json=dict(
        RESCUE, contract_signature_name="")).status_code == 422
    r = client.post("/rescue-requests", json=RESCUE)
    assert r.status_code == 201, r.text
    ref, contract_url = r.json()["reference"], r.json()["contract_url"]
    assert contract_url.startswith(f"/contract/{ref}?token=")
    # filled contract needs token (or API key)
    assert client.get(f"/contract/{ref}").status_code == 403
    filled = client.get(contract_url)
    assert filled.status_code == 200
    assert "Test Customer" in filled.text and "e-signed" in filled.text
    assert "Operator:</b> not yet e-signed" in filled.text
    assert "AB12 CDE" in filled.text
    # operator must e-sign standing contract at signup
    assert client.post("/operator-signups", json=dict(
        SIGNUP, contract_accepted=False)).status_code == 422
    op = client.post("/operator-signups", json=SIGNUP)
    assert op.status_code == 201, op.text
    op_ref = op.json()["reference"]
    # per-job acceptance: guards then success
    base = {"job_reference": ref, "operator_reference": op_ref,
            "phone": SIGNUP["phone"], "signature_name": "Test Operator",
            "accepted": True}
    assert client.post("/api/v1/contract-accept",
                       json=dict(base, accepted=False)).status_code == 422
    assert client.post("/api/v1/contract-accept",
                       json=dict(base, phone="07700900999")).status_code == 403
    assert client.post("/api/v1/contract-accept",
                       json=dict(base, token="wrong")).status_code == 403
    ok = client.post("/api/v1/contract-accept", json=base)
    assert ok.status_code == 200, ok.text
    assert ok.json()["accepted"] is True
    filled2 = client.get(contract_url)
    assert "Operator e-signed:</b> Test Operator" in filled2.text
    accept_page = client.get("/contract/accept")
    assert accept_page.status_code == 200
    assert "Accept this job" in accept_page.text


def test_logo_and_icons(client):
    home = client.get("/app")
    assert home.status_code == 200
    assert 'class="rn-logo"' in home.text and "Rescue Now logo" in home.text
    assert "/favicon.svg" in home.text and "/apple-touch-icon.png" in home.text
    for path in ("/terms", "/contract", "/request-rescue",
                 "/operator-signup", "/operator-documents", "/navigate"):
        page = client.get(path)
        assert page.status_code == 200, path
        assert 'class="rn-logo"' in page.text, path
        assert "__RN_" not in page.text, path
    fav = client.get("/favicon.svg")
    assert fav.status_code == 200
    assert fav.headers["content-type"].startswith("image/svg+xml")
    assert "<svg" in fav.text and "#e8590c" in fav.text
    assert client.get("/logo.svg").status_code == 200
    ico = client.get("/favicon.ico")
    assert ico.status_code == 200 and ico.content[:8] == b"\x89PNG\r\n\x1a\n"
    apple = client.get("/apple-touch-icon.png")
    assert apple.status_code == 200 and apple.content[:8] == b"\x89PNG\r\n\x1a\n"
    assert len(apple.content) > 5000


def test_contact_and_social_links(client):
    for path in ("/app", "/request-rescue", "/operator-signup",
                 "/terms", "/contract"):
        page = client.get(path)
        assert page.status_code == 200, path
        assert "mailto:rescuenowuk@outlook.com" in page.text, path
        assert "instagram.com/rescuenowuk" in page.text, path
        assert "facebook.com/profile.php?id=61597316173367" in page.text, path


# ---------------------------------------------------------------------------
# Adverse weather uplift (18 Dec 2026)
# ---------------------------------------------------------------------------

WEATHER = {"trigger": "met_office",
           "reason": "Met Office amber warning — wind, your area"}


def quote_weather(distance, vehicle_class="car", ooh=False, tariff="emergency",
                  weather=WEATHER):
    return compute_quote(DEFAULT_PRICING_RULE, vehicle_class, Decimal(str(distance)),
                         ooh, None, tariff=tariff, weather=weather)


def test_weather_uplift_alone():
    q = quote_weather(12)  # subtotal 7500 + 7 x 240 = 9180
    assert q["weather_uplift_pence"] == 1377  # 15% of £91.80
    assert q["weather_uplift_pct"] == 15
    assert q["ooh_uplift_pence"] == 0
    assert q["uplift_pence"] == 1377
    assert q["total_pence"] == 10557
    assert q["weather_trigger"] == "met_office"
    assert "amber" in q["weather_reason"]


def test_weather_uplift_split_75_25_on_uplifted_total():
    q = quote_weather(12)
    assert q["driver_payout_pence"] + q["platform_fee_pence"] == q["total_pence"]
    assert q["driver_payout_pence"] == 7918  # 75% of £105.57, rounded half-up
    assert q["platform_fee_pence"] == 2639


def test_weather_uplift_keeps_total_identity():
    for distance in (0, 7.3, 29.9, 120):
        for ooh in (False, True):
            q = quote_weather(distance, ooh=ooh)
            assert q["total_pence"] == (
                q["base_fee_pence"] + q["mileage_pence"] + q["uplift_pence"] + q["extras_pence"]
            )
            assert q["uplift_pence"] == q["ooh_uplift_pence"] + q["weather_uplift_pence"]


def test_planned_ooh_plus_weather_capped_at_25():
    q = quote_weather(12, ooh=True, tariff="planned")  # subtotal 5500 + 7 x 195 = 6865
    assert q["ooh_uplift_pence"] == 1030  # 15% of £68.65
    assert q["uplift_pence"] == 1716  # capped at 25% of £68.65, not 30%
    assert q["weather_uplift_pence"] == 686
    assert q["weather_uplift_pct"] == 10  # only 10 points fit under the cap
    assert q["total_pence"] == 8581


def test_emergency_ooh_plus_weather_adds_nothing():
    q = quote_weather(10, ooh=True)  # emergency OOH is already +25%
    assert q["weather_uplift_pence"] == 0
    assert q["weather_uplift_pct"] == 0
    assert q["uplift_pence"] == 2175
    assert q["total_pence"] == 10875


def test_weather_never_touches_cancellation_or_attendance_fees():
    q = quote_weather(12)
    assert q["cancellation_fee_pence"] == 2500
    assert q["attendance_fee_pence"] == 9000
    qp = quote_weather(12, tariff="planned")
    assert qp["cancellation_fee_pence"] == 2000
    assert qp["attendance_fee_pence"] == 6500


def test_no_weather_no_uplift_fields_change():
    q = quote(17.5)
    assert q["weather_uplift_pence"] == 0
    assert q["weather_reason"] is None
    assert q["weather_trigger"] is None
    assert q["total_pence"] == 10500


def test_pricing_endpoint_includes_weather_uplift(client):
    body = client.get("/pricing").json()
    assert body["weather_uplift"]["pct"] == 15
    assert body["weather_uplift"]["combined_cap_pct"] == 25


def test_terms_and_contract_mention_weather_uplift(client):
    assert "adverse-weather uplift of up to 15%" in client.get("/terms").text
    assert "adverse-weather uplift of up to 15%" in client.get("/contract").text


def test_weather_manual_override_on_and_off(client):
    r = client.post("/admin/weather-override", headers=HEADERS,
                    json={"mode": "on", "reason": "Snow and ice — dispatch override"})
    assert r.status_code == 200
    r = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False})
    q = r.json()["quote"]
    assert q["weather_uplift_pence"] == 1377
    assert q["weather_trigger"] == "manual_override"
    assert q["weather_reason"] == "Snow and ice — dispatch override"
    assert q["total_pence"] == 10557
    # OFF suppresses the uplift entirely.
    client.post("/admin/weather-override", headers=HEADERS, json={"mode": "off"})
    r = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False})
    q = r.json()["quote"]
    assert q["weather_uplift_pence"] == 0
    assert q["total_pence"] == 9180
    client.post("/admin/weather-override", headers=HEADERS, json={"mode": "auto"})


def test_weather_override_requires_key(client):
    assert client.post("/admin/weather-override", json={"mode": "on"}).status_code == 401
    assert client.get("/admin/weather-override").status_code == 401


def test_weather_env_override(client, monkeypatch):
    monkeypatch.setenv("RESCUENOW_WEATHER_OVERRIDE", "on")
    monkeypatch.setenv("RESCUENOW_WEATHER_OVERRIDE_REASON", "Storm Eunice — env override")
    r = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False})
    q = r.json()["quote"]
    assert q["weather_uplift_pence"] == 1377
    assert q["weather_trigger"] == "manual_override"


def test_met_office_trigger_and_graceful_failure(client, monkeypatch):
    import main

    monkeypatch.setattr(main, "met_office_warning_for",
                        lambda lat, lng, text=None: dict(WEATHER))
    r = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False,
                                     "pickup_lat": 51.5, "pickup_lng": -0.6})
    q = r.json()["quote"]
    assert q["weather_uplift_pence"] == 1377
    assert q["weather_trigger"] == "met_office"

    def boom(lat, lng, text=None):
        raise RuntimeError("feed down")

    monkeypatch.setattr(main, "met_office_warning_for", boom)
    r = client.post("/quotes", json={"vehicle_class": "car", "distance_miles": 12,
                                     "out_of_hours": False})
    assert r.status_code == 200  # a broken weather feed never blocks a quote
    assert r.json()["quote"]["weather_uplift_pence"] == 0


def test_weather_uplift_stored_on_quote_record(client):
    client.post("/admin/weather-override", headers=HEADERS,
                json={"mode": "on", "reason": "Storm — dispatch override"})
    r = client.post("/quotes", headers=HEADERS, json={
        "vehicle_class": "car", "distance_miles": 12, "out_of_hours": False,
        "customer": CUSTOMER,
        "pickup_location": "Slough", "dropoff_location": "Reading",
    })
    body = r.json()
    assert body["stored"] is True
    assert body["quote"]["weather_uplift_pence"] == 1377
    assert body["quote"]["weather_trigger"] == "manual_override"
    assert body["quote"]["total_pence"] == 10557
    job = client.get(f"/jobs/{body['job_id']}", headers=HEADERS).json()
    assert job["quote"]["weather_uplift_pence"] == 1377
    assert job["quote"]["weather_reason"] == "Storm — dispatch override"
    assert job["quote"]["total_pence"] == 10557
    client.post("/admin/weather-override", headers=HEADERS, json={"mode": "auto"})


# ---------------------------------------------------------------------------
# Met Office WarningsRSS feed (the real free feed is RSS/XML, not JSON)
# ---------------------------------------------------------------------------
# Real item shape, e.g.:
#   <title>Yellow warning of thunderstorm affecting
#     London &amp; South East England</title>
#   <description>Yellow warning of thunderstorm affecting London &amp;
#     South East England: Bracknell Forest, ..., Slough, ... valid from
#     1100 Sun 18 Jun to 2259 Sun 18 Jun</description>
# The fetch is mocked throughout — no live network in tests.

from datetime import datetime, timedelta

SLOUGH = (51.51, -0.59)    # inside the London & South East England box
CARDIFF = (51.48, -3.18)   # inside the Wales box
MET_OFFICE_RSS_URL = (
    "https://www.metoffice.gov.uk/public/data/PWSCache/WarningsRSS/Region/UK"
)


def _rss_feed(*items):
    body = "".join(
        "<item><title>{}</title>"
        "<link>https://www.metoffice.gov.uk/weather/warnings-and-advice/"
        "uk-warnings</link><description>{}</description></item>".format(
            title.replace("&", "&amp;"), description.replace("&", "&amp;"))
        for title, description in items
    )
    return (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<rss version="2.0"><channel>'
        "<title>Met Office warnings for UK</title>"
        "<description>Weather warnings of severe and extreme weather "
        "from the Met Office</description>"
        f"{body}</channel></rss>"
    )


def _valid_window(start_hours, end_hours):
    import main

    now = datetime.now(main.LONDON)
    fmt = "%H%M %a %d %b"
    return "valid from {} to {}".format(
        (now + timedelta(hours=start_hours)).strftime(fmt),
        (now + timedelta(hours=end_hours)).strftime(fmt),
    )


def _warning_item(level, hazard, region, areas, start_hours=-2, end_hours=6):
    headline = f"{level} warning of {hazard} affecting {region}"
    return headline, f"{headline}: {areas} {_valid_window(start_hours, end_hours)}"


def _mock_feed(monkeypatch, body):
    """Point the weather check at the real feed URL but serve `body`
    from memory; returns the list of URLs actually requested."""
    import urllib.request

    requested = []
    payload = body.encode("utf-8") if isinstance(body, str) else body

    class FakeResponse:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def read(self, size=-1):
            return payload if size is None or size < 0 else payload[:size]

    def fake_urlopen(req, timeout=None):
        requested.append(req.full_url)
        return FakeResponse()

    monkeypatch.setenv("RESCUENOW_MET_OFFICE_WARNINGS_URL", MET_OFFICE_RSS_URL)
    monkeypatch.delenv("RESCUENOW_WEATHER_OVERRIDE", raising=False)
    monkeypatch.setattr(urllib.request, "urlopen", fake_urlopen)
    return requested


def test_rss_amber_warning_matching_pickup_region_triggers(monkeypatch):
    import main

    requested = _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "wind", "London & South East England",
        "Bracknell Forest, Buckinghamshire, Greater London, Reading, "
        "Slough, Surrey, Windsor and Maidenhead")))
    found = main.met_office_warning_for(*SLOUGH, "Slough")
    assert requested == [MET_OFFICE_RSS_URL]
    assert found["trigger"] == "met_office"
    assert "amber" in found["reason"]
    assert "wind" in found["reason"]
    assert "London & South East England" in found["reason"]

    # Red qualifies for any hazard too.
    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Red", "fog", "London & South East England", "Slough, Surrey")))
    assert main.met_office_warning_for(*SLOUGH)["trigger"] == "met_office"


def test_rss_yellow_rain_does_not_trigger(monkeypatch):
    import main

    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Yellow", "rain", "London & South East England",
        "Greater London, Kent, Slough, Surrey")))
    assert main.met_office_warning_for(*SLOUGH, "Slough") is None


def test_rss_yellow_snow_ice_and_flood_trigger(monkeypatch):
    import main

    for hazard in ("snow", "snow, ice", "ice", "flood"):
        _mock_feed(monkeypatch, _rss_feed(_warning_item(
            "Yellow", hazard, "London & South East England",
            "Buckinghamshire, Oxfordshire, Slough")))
        found = main.met_office_warning_for(*SLOUGH)
        assert found is not None, hazard
        assert "yellow" in found["reason"]


def test_rss_warning_for_another_region_does_not_trigger(monkeypatch):
    import main

    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "rain", "Wales", "Cardiff, Newport, Swansea")))
    assert main.met_office_warning_for(*SLOUGH, "Slough") is None
    # The same warning does trigger for a pickup inside its region.
    assert main.met_office_warning_for(*CARDIFF) is not None


def test_rss_expired_warning_does_not_trigger(monkeypatch):
    import main

    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "wind", "London & South East England", "Slough, Surrey",
        start_hours=-30, end_hours=-5)))
    assert main._fetch_met_office_warnings() == []
    assert main.met_office_warning_for(*SLOUGH) is None


def test_rss_not_yet_valid_warning_does_not_trigger(monkeypatch):
    import main

    # The feed carries warnings issued for future days; tomorrow's
    # warning must not uplift today's quote.
    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "snow", "London & South East England", "Slough, Surrey",
        start_hours=24, end_hours=30)))
    assert main._fetch_met_office_warnings() == []
    assert main.met_office_warning_for(*SLOUGH) is None


def test_rss_malformed_xml_returns_no_uplift(monkeypatch):
    import main

    for body in ("<rss><channel><item><title>Amber warning of wind",
                 "not xml, not json",
                 ""):
        _mock_feed(monkeypatch, body)
        assert main._fetch_met_office_warnings() == []
        assert main.met_office_warning_for(*SLOUGH) is None

    # A well-formed feed with no warning items (the usual state).
    _mock_feed(monkeypatch, _rss_feed())
    assert main._fetch_met_office_warnings() == []
    assert main.met_office_warning_for(*SLOUGH) is None


def test_rss_unknown_region_item_is_skipped(monkeypatch):
    import main

    # An unrecognised area must never be read as "applies everywhere".
    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "wind", "Atlantis", "Somewhere")))
    assert main._fetch_met_office_warnings() == []
    assert main.met_office_warning_for(*SLOUGH) is None


def test_rss_parser_maps_feed_region_names_and_validity():
    import main

    now = datetime(2026, 12, 18, 10, 30, tzinfo=main.LONDON)
    feed = _rss_feed((
        "Yellow warning of snow, ice affecting Highlands & Eilean Siar",
        "Yellow warning of snow, ice affecting Highlands & Eilean Siar: "
        "Highland, Na h-Eileanan Siar valid from 0600 Fri 18 Dec "
        "to 2259 Fri 18 Dec",
    ))
    warnings = main._parse_met_office_rss(feed, now=now)
    assert len(warnings) == 1
    warning = warnings[0]
    assert warning["level"] == "yellow"
    assert warning["hazard"] == "snow, ice"
    # Feed says "Highlands"; the bounding-box name is "Highland".
    assert warning["regions"] == ["Highland & Eilean Siar"]
    assert warning["valid_from"] == "2026-12-18T06:00:00+00:00"
    assert warning["valid_to"] == "2026-12-18T22:59:00+00:00"


def test_rss_validity_spanning_new_year():
    import main

    now = datetime(2027, 1, 1, 1, 0, tzinfo=main.LONDON)
    feed = _rss_feed((
        "Amber warning of wind affecting Wales",
        "Amber warning of wind affecting Wales: Cardiff, Swansea "
        "valid from 1800 Thu 31 Dec to 0600 Fri 01 Jan",
    ))
    warnings = main._parse_met_office_rss(feed, now=now)
    assert len(warnings) == 1
    assert warnings[0]["valid_from"].startswith("2026-12-31T18:00")
    assert warnings[0]["valid_to"].startswith("2027-01-01T06:00")


def test_json_feed_still_works(monkeypatch):
    import json

    import main

    _mock_feed(monkeypatch, json.dumps([{
        "warningLevel": "Amber", "weatherType": "Wind",
        "regions": ["London & South East England"],
    }]))
    assert main._fetch_met_office_warnings() == [{
        "level": "amber", "hazard": "wind",
        "regions": ["London & South East England"],
    }]
    assert main.met_office_warning_for(*SLOUGH)["trigger"] == "met_office"

    _mock_feed(monkeypatch, json.dumps({"features": [{"properties": {
        "level": "yellow", "hazard": "snow",
        "regions": [{"name": "Wales"}],
    }}]}))
    assert main.met_office_warning_for(*CARDIFF)["trigger"] == "met_office"
    assert main.met_office_warning_for(*SLOUGH) is None


def test_rss_feed_drives_quote_uplift_end_to_end(client, monkeypatch):
    _mock_feed(monkeypatch, _rss_feed(_warning_item(
        "Amber", "wind", "London & South East England",
        "Greater London, Slough, Surrey")))
    r = client.post("/quotes", json={
        "vehicle_class": "car", "distance_miles": 12,
        "out_of_hours": False,
        "pickup_lat": SLOUGH[0], "pickup_lng": SLOUGH[1],
        "pickup_location": "Slough",
    })
    assert r.status_code == 200
    q = r.json()["quote"]
    assert q["weather_uplift_pence"] == 1377  # +15% of the £91.80 subtotal
    assert q["weather_uplift_pct"] == 15
    assert q["weather_trigger"] == "met_office"
    assert "amber" in q["weather_reason"]
    assert q["total_pence"] == 10557
    # Cancellation/attendance fees never carry the uplift.
    assert q["cancellation_fee_pence"] == 2500
    assert q["attendance_fee_pence"] == 9000

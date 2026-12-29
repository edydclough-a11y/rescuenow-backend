"""Phase 1 tests: authenticated portals (customer / driver / staff).

Covers register/login happy paths per role, wrong-password rejection, role
gating, driver-account linking via the reference + mobile claim flow, and the
staff approve flow through the staff dashboard.
"""
import os
import tempfile

import pytest
from fastapi.testclient import TestClient

os.environ.pop("SUPABASE_URL", None)
os.environ.pop("SUPABASE_KEY", None)

from main import SQLiteStore, create_app  # noqa: E402

API_KEY = "<MASKED_SECRET_001>"
HEADERS = {"X-API-Key": API_KEY}

SIGNUP = {
    "name": "Test Operator", "phone": "07700 900123", "email": "op@example.co.uk",
    "base_area": "Slough SL2", "service_radius_miles": 30,
    "hours_text": "Mon-Sat 07:00-19:00", "licence_categories": ["B", "C1"],
    "licence_expiry": "2030-01-01", "hire_reward_expiry": "2027-06-30",
    "vehicles_carried_limit_gbp": 50000, "declares_hire_reward": True,
    "vehicle_type": "flatbed", "vehicle_make": "Iveco", "vehicle_model": "Daily",
    "registration": "ab12 cde", "mot_expiry": "2027-03-15", "max_payload_kg": 3500,
    "has_winch": True, "has_jump_pack": True, "motorway_work": True,
    "consent": True, "contract_accepted": True,
    "contract_signature_name": "Test Operator",
}

RESCUE = {
    "name": "Test Customer", "phone": "07700 900456", "email": "cust@example.co.uk",
    "request_type": "emergency", "job_type": "breakdown", "vehicle_class": "car",
    "vehicle_registration": "AB12 CDE",
    "pickup_location": "Test Street, Slough", "pickup_postcode": "SL2 5HG",
    "dropoff_location": "Test Garage, Windsor", "dropoff_postcode": "SL4 1AA",
    "distance_miles": 17.5, "issue_description": "Clutch gone", "photo_count": 2,
    "photo_described": True, "rolls_freely": True, "wheels_attached": True,
    "multistorey_or_underground": False, "has_keys": True,
    "accident_damage_affects_loading": False, "consent": True,
    "contract_accepted": True, "contract_signature_name": "Test Customer",
}


class Env:
    def __init__(self, client, store):
        self.client = client
        self.store = store


@pytest.fixture()
def env(monkeypatch):
    monkeypatch.setenv("RESCUENOW_API_KEY", API_KEY)
    monkeypatch.setenv("AUTH_SECRET", "test-secret-value")
    monkeypatch.setenv("STAFF_EMAIL", "staff@example.co.uk")
    monkeypatch.setenv("STAFF_PASSWORD", "staff-pass-123")
    monkeypatch.setenv("RESCUENOW_DOC_DIR", tempfile.mkdtemp())
    monkeypatch.delenv("AI_CHAT_API_KEY", raising=False)
    tmp = tempfile.mkdtemp()
    store = SQLiteStore(os.path.join(tmp, "test.db"))
    with TestClient(create_app(store)) as client:
        yield Env(client, store)


def signup_operator(env, **overrides):
    payload = dict(SIGNUP)
    payload.update(overrides)
    r = env.client.post("/operator-signups", json=payload)
    assert r.status_code == 201, r.text
    return r.json()


def register_customer(env, phone="07700 900456", email="cust@example.co.uk",
                      password="customer-pass-1"):
    return env.client.post("/register", data={
        "name": "Test Customer", "email": email, "phone": phone,
        "password": password}, follow_redirects=False)


# --------------------------------------------------------------------------
def test_customer_register_login_happy_path(env):
    r = register_customer(env)
    assert r.status_code == 303 and r.headers["location"] == "/account"
    r = env.client.get("/account")
    assert r.status_code == 200 and "Your bookings" in r.text
    env.client.get("/logout")
    r = env.client.get("/account", follow_redirects=False)
    assert r.status_code == 303 and r.headers["location"].startswith("/login")
    r = env.client.post("/login", data={
        "email": "cust@example.co.uk", "password": "customer-pass-1"},
        follow_redirects=False)
    assert r.status_code == 303 and r.headers["location"] == "/account"
    assert env.client.get("/account").status_code == 200


def test_customer_wrong_password_rejected(env):
    register_customer(env)
    env.client.get("/logout")
    r = env.client.post("/login", data={
        "email": "cust@example.co.uk", "password": "wrong-password"})
    assert r.status_code == 200 and "not recognised" in r.text
    r = env.client.get("/account", follow_redirects=False)
    assert r.status_code == 303


def test_role_gating(env):
    register_customer(env)
    assert env.client.get("/driver").status_code == 403
    assert env.client.get("/staff").status_code == 403
    env.client.get("/logout")
    # Unauthenticated visitors are bounced to login, not shown the pages.
    for path in ("/account", "/driver", "/staff"):
        r = env.client.get(path, follow_redirects=False)
        assert r.status_code == 303 and r.headers["location"].startswith("/login")


def test_customer_dashboard_shows_only_own_jobs(env):
    env.client.post("/rescue-requests", json=RESCUE)
    other = dict(RESCUE, phone="07700 900999",
                 pickup_location="Other Town Pickup")
    env.client.post("/rescue-requests", json=other)
    register_customer(env)  # phone matches the first request
    r = env.client.get("/account")
    assert r.status_code == 200
    assert "Test Street, Slough" in r.text
    assert "Other Town Pickup" not in r.text


def test_driver_account_linking(env):
    body = signup_operator(env)
    reference = body["reference"]
    # Wrong mobile cannot claim the account.
    r = env.client.post("/register/driver", data={
        "reference": reference, "phone": "07700 900999",
        "email": "driver@example.co.uk", "password": "driver-pass-1"})
    assert r.status_code == 200 and "does not match" in r.text
    assert env.client.get("/driver", follow_redirects=False).status_code == 303
    # Correct reference + registered mobile claims it.
    r = env.client.post("/register/driver", data={
        "reference": reference, "phone": SIGNUP["phone"],
        "email": "driver@example.co.uk", "password": "driver-pass-1"},
        follow_redirects=False)
    assert r.status_code == 303 and r.headers["location"] == "/driver"
    r = env.client.get("/driver")
    assert r.status_code == 200
    assert "Test Operator" in r.text and reference in r.text
    # Driver role cannot open the staff area.
    assert env.client.get("/staff").status_code == 403


def test_staff_login_and_approve_flow(env):
    body = signup_operator(env)
    driver_id = body["driver_id"]
    # Public staff signup does not exist.
    assert env.client.get("/register/staff").status_code == 404
    r = env.client.post("/login", data={
        "email": "staff@example.co.uk", "password": "staff-pass-123"},
        follow_redirects=False)
    assert r.status_code == 303 and r.headers["location"] == "/staff"
    r = env.client.get("/staff")
    assert r.status_code == 200 and "Platform health" in r.text
    r = env.client.post(f"/staff/drivers/{driver_id}/verification", data={
        "verification_status": "approved"}, follow_redirects=False)
    assert r.status_code == 303
    driver = env.client.get(f"/drivers/{driver_id}", headers=HEADERS).json()
    assert driver["verification_status"] == "approved"

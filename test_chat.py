"""AI assistant tests: deterministic mode (the no-key default deployment).

Covers the driver blocker explanation from a real verification record, the
customer fee quote from live pricing, dispute intake creating a legal-log
entry, role scoping (a customer cannot reach another customer's job), and
the no-key default path.
"""
import os
import tempfile

import pytest
from fastapi.testclient import TestClient

os.environ.pop("SUPABASE_URL", None)
os.environ.pop("SUPABASE_KEY", None)

from main import SQLiteStore, TARIFFS, create_app  # noqa: E402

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
    monkeypatch.setenv("RESCUENOW_DOC_DIR", tempfile.mkdtemp())
    monkeypatch.delenv("AI_CHAT_API_KEY", raising=False)
    tmp = tempfile.mkdtemp()
    store = SQLiteStore(os.path.join(tmp, "test.db"))
    with TestClient(create_app(store)) as client:
        yield Env(client, store)


def chat(env, message):
    r = env.client.post("/chat/message", json={"message": message})
    assert r.status_code == 200, r.text
    return r.json()


def claim_driver(env):
    r = env.client.post("/operator-signups", json=SIGNUP)
    assert r.status_code == 201, r.text
    reference = r.json()["reference"]
    r = env.client.post("/register/driver", data={
        "reference": reference, "phone": SIGNUP["phone"],
        "email": "driver@example.co.uk", "password": "driver-pass-1"},
        follow_redirects=False)
    assert r.status_code == 303
    return reference


def register_customer(env, phone, email):
    r = env.client.post("/register", data={
        "name": "Test Customer", "email": email, "phone": phone,
        "password": "customer-pass-1"}, follow_redirects=False)
    assert r.status_code == 303, r.text


# --------------------------------------------------------------------------
def test_chat_driver_blocker_explanation(env):
    claim_driver(env)  # signed up, no documents uploaded
    body = chat(env, "Why am I not approved yet?")
    assert body["intent"] == "driver_blockers"
    assert "driving licence" in body["reply"]
    assert "insurance" in body["reply"]
    # The explanation comes from the driver's real verification record.
    transcripts = env.store.list_chat_messages()
    assert transcripts and transcripts[0]["role"] == "driver"


def test_chat_customer_fee_quote_from_live_pricing(env):
    body = chat(env, "What is the cancellation fee and attendance fee?")
    assert body["intent"] == "fees"
    emergency = TARIFFS["emergency"]
    assert f"£{emergency['cancellation_fee_pence'] / 100:.2f}" in body["reply"]
    assert f"£{emergency['attendance_fee_pence'] / 100:.2f}" in body["reply"]


def test_chat_dispute_intake_creates_legal_entry(env):
    body = chat(env, "I want to make a complaint about my booking, the operator never showed up")
    assert body["intent"] == "legal_intake"
    entries = env.store.list_legal_entries()
    assert len(entries) == 1
    assert entries[0]["kind"] == "complaint"
    assert entries[0]["deadline"]  # a response deadline was set automatically
    # ...and it is flagged on the staff exception queue too.
    queue = env.store.list_staff_queue(status="open")
    assert any(i["kind"] == "legal" for i in queue)


def test_chat_role_scoping_other_customers_job(env):
    # Customer B's job.
    r = env.client.post("/rescue-requests", json=RESCUE)
    assert r.status_code == 201, r.text
    reference = r.json()["reference"]
    job_id = r.json()["job_id"]
    # Customer A (different phone) registers and tries to cancel B's job.
    register_customer(env, phone="07700 900777", email="a@example.co.uk")
    body = chat(env, f"cancel {reference} confirm")
    assert "isn't on your account" in body["reply"]
    job = env.store.get_job(job_id)
    assert job["status"] != "cancelled"


def test_chat_no_key_default_path(env):
    # No AI_CHAT_API_KEY in the environment: deterministic mode answers.
    assert "AI_CHAT_API_KEY" not in os.environ
    body = chat(env, "How do I share my location?")
    assert body["intent"] in ("driver_online", "fallback")
    assert body["reply"]

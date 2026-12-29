"""Phase 2 tests: automated verification, auto-suspend and dispatch.

Covers the auto-approval clean pass, the ambiguous case approved under the
default full-auto policy (with the ambiguity recorded in the audit trail),
the hard-fail case (no insurance uploaded), the expired-document
auto-suspend, and dispatch matching order + timeout fallover.
"""
import os
import tempfile
from datetime import datetime, timedelta, timezone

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

CUSTOMER = {"name": "Test Customer", "phone": "07700 900456",
            "email": "cust@example.co.uk"}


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


def make_pdf(text: str) -> bytes:
    """Minimal one-page PDF with an uncompressed text stream."""
    stream = f"BT /F1 12 Tf 50 700 Td ({text}) Tj ET".encode()
    parts = [b"%PDF-1.4\n"]
    offsets = []
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
        b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
        b"/Contents 4 0 R /Resources << /Font << /F1 5 0 R >> >> >>",
        b"<< /Length " + str(len(stream)).encode() + b" >>\nstream\n"
        + stream + b"\nendstream",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
    ]
    for i, obj in enumerate(objects, start=1):
        offsets.append(sum(len(p) for p in parts))
        parts.append(f"{i} 0 obj\n".encode() + obj + b"\nendobj\n")
    parts.append(b"trailer << /Root 1 0 R >>\n%%EOF")
    return b"".join(parts)


def signup_operator(env, **overrides):
    payload = dict(SIGNUP)
    payload.update(overrides)
    r = env.client.post("/operator-signups", json=payload)
    assert r.status_code == 201, r.text
    return r.json()


def upload(env, reference, phone, doc_type, filename, content, ctype):
    r = env.client.post("/operator-documents", data={
        "reference": reference, "phone": phone, "doc_type": doc_type},
        files={"file": (filename, content, ctype)})
    assert r.status_code == 201, r.text
    return r.json()


def upload_licence(env, body):
    return upload(env, body["reference"], SIGNUP["phone"], "driving_licence",
                  "licence.jpg", b"\xff\xd8\xff\xe0 fake jpeg", "image/jpeg")


def driver_status(env, driver_id):
    return env.client.get(f"/drivers/{driver_id}", headers=HEADERS).json()


CLEAN_INSURANCE = (
    "Certificate of Motor Insurance. Policyholder: Test Operator. "
    "Business description: Vehicle Recovery and Breakdown Services. "
    "Use: the carriage of goods for hire and reward is covered."
)
AMBIGUOUS_INSURANCE = (
    "Certificate of Motor Insurance. Policyholder: Example Recovery Ltd. "
    "Business: vehicle recovery. This policy excludes use for hire or reward."
)


# --------------------------------------------------------------------------
def test_auto_approve_clean_pass(env):
    body = signup_operator(env)
    driver_id = body["driver_id"]
    upload_licence(env, body)
    # Insurance not uploaded yet: hard fail, no approval.
    assert driver_status(env, driver_id)["verification_status"] == "pending"
    upload(env, body["reference"], SIGNUP["phone"], "insurance_certificate",
           "insurance.pdf", make_pdf(CLEAN_INSURANCE), "application/pdf")
    driver = driver_status(env, driver_id)
    assert driver["verification_status"] == "approved"
    checks = env.store.list_verification_checks(driver_id=driver_id)
    assert checks and checks[0]["outcome"] == "approved"
    assert checks[0]["blockers"] == []
    assert any(n["kind"] == "approved" for n in
               env.store.list_notifications(driver_id))


def test_auto_approve_ambiguous_full_auto(env):
    body = signup_operator(env)
    driver_id = body["driver_id"]
    upload_licence(env, body)
    upload(env, body["reference"], SIGNUP["phone"], "insurance_certificate",
           "insurance.pdf", make_pdf(AMBIGUOUS_INSURANCE), "application/pdf")
    # Full-auto policy (the default): ambiguous wording still approves, and
    # the ambiguity is preserved in the audit trail.
    assert driver_status(env, driver_id)["verification_status"] == "approved"
    checks = env.store.list_verification_checks(driver_id=driver_id)
    latest = checks[0]
    assert latest["outcome"] == "approved"
    assert latest["policy"]["auto_approve_ambiguous"] is True
    assert any("exclusion" in a for a in latest["ambiguities"])


def test_ambiguous_queues_when_full_auto_off(env, monkeypatch):
    monkeypatch.setenv("AUTO_APPROVE_AMBIGUOUS", "false")
    body = signup_operator(env)
    driver_id = body["driver_id"]
    upload_licence(env, body)
    upload(env, body["reference"], SIGNUP["phone"], "insurance_certificate",
           "insurance.pdf", make_pdf(AMBIGUOUS_INSURANCE), "application/pdf")
    assert driver_status(env, driver_id)["verification_status"] == "pending"
    checks = env.store.list_verification_checks(driver_id=driver_id)
    assert checks[0]["outcome"] == "review"


def test_hard_fail_missing_insurance(env):
    body = signup_operator(env)
    driver_id = body["driver_id"]
    upload_licence(env, body)
    assert driver_status(env, driver_id)["verification_status"] == "pending"
    checks = env.store.list_verification_checks(driver_id=driver_id)
    assert checks[0]["outcome"] == "hard_fail"
    assert any("insurance" in b for b in checks[0]["blockers"])
    notes = env.store.list_notifications(driver_id)
    assert any(n["kind"] == "documents_missing" for n in notes)


def test_expired_document_auto_suspend(env):
    body = signup_operator(env)
    driver_id = body["driver_id"]
    upload_licence(env, body)
    upload(env, body["reference"], SIGNUP["phone"], "insurance_certificate",
           "insurance.pdf", make_pdf(CLEAN_INSURANCE), "application/pdf")
    assert driver_status(env, driver_id)["verification_status"] == "approved"
    env.store.update_driver(driver_id, {"licence_expiry": "2020-01-01"}, {})
    r = env.client.post("/admin/expiry-sweep", headers=HEADERS)
    assert r.status_code == 200 and driver_id in r.json()["suspended"]
    assert driver_status(env, driver_id)["verification_status"] == "suspended"
    assert any(n["kind"] == "suspended" for n in
               env.store.list_notifications(driver_id))


def _approved_online(env, phone, registration, reference_holder):
    body = signup_operator(env, phone=phone, registration=registration,
                           email=f"{phone}@example.co.uk")
    reference_holder.append(body["reference"])
    env.client.patch(f"/drivers/{body['driver_id']}", headers=HEADERS,
                     json={"verification_status": "approved"})
    env.client.patch(f"/drivers/{body['driver_id']}", headers=HEADERS,
                     json={"is_online": True})
    return body


def test_dispatch_matching_order_and_timeout_fallover(env):
    refs = []
    near = _approved_online(env, "07700 900111", "NE11 AAA", refs)
    far = _approved_online(env, "07700 900222", "FA22 BBB", refs)
    # Live locations: near operator ~0.6 miles from the pickup, far in Manchester.
    for ref, lat, lng in ((refs[0], 51.515, -0.600), (refs[1], 53.480, -2.240)):
        r = env.client.post("/api/v1/operator-location", json={
            "operator_reference": ref, "lat": lat, "lng": lng,
            "status": "available", "sharing": True})
        assert r.status_code == 200, r.text
    # Stored job with pickup coordinates near the first operator.
    r = env.client.post("/quotes", headers=HEADERS, json={
        "vehicle_class": "car", "distance_miles": 10, "out_of_hours": False,
        "pickup_location": "Slough", "dropoff_location": "Reading",
        "pickup_lat": 51.5105, "pickup_lng": -0.595,
        "dropoff_lat": 51.4543, "dropoff_lng": -0.9781,
        "customer": CUSTOMER})
    assert r.status_code == 200, r.text
    job_id = r.json()["job_id"]
    r = env.client.post("/jobs", headers=HEADERS, json={"job_id": job_id})
    assert r.status_code == 201 and r.json()["status"] == "requested"
    # The tick offers the job to the NEAREST eligible operator first.
    r = env.client.post("/admin/dispatch-tick", headers=HEADERS)
    assert r.status_code == 200
    offers = env.store.list_offers(job_id)
    assert len(offers) == 1 and offers[0]["driver_id"] == near["driver_id"]
    assert env.store.get_job(job_id)["status"] == "searching"
    # The offer times out -> the tick expires it and offers the next nearest.
    past = (datetime.now(timezone.utc) - timedelta(minutes=5)).isoformat()
    env.store.update_offer(offers[0]["id"], {"expires_at": past})
    env.client.post("/admin/dispatch-tick", headers=HEADERS)
    offers = env.store.list_offers(job_id)
    assert offers[0]["status"] == "expired"
    assert offers[1]["driver_id"] == far["driver_id"]
    # The second operator accepts via the offer-response endpoint.
    r = env.client.post(f"/api/v1/job-offers/{offers[1]['id']}/respond", json={
        "operator_reference": refs[1], "phone": "07700 900222", "accept": True})
    assert r.status_code == 200, r.text
    job = env.store.get_job(job_id)
    assert job["status"] == "assigned" and job["driver_id"] == far["driver_id"]

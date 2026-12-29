-- Rescue Now automation layer: verification audit log, dispatch offers,
-- staff exception queue, operator notifications, legal log, chat transcripts.
-- Run once in Supabase (Allied-recovery-db, auevpwujhrtgjtnemdmp) BEFORE
-- deploying the automation build. Approvals are fully automated under
-- Mario's full-auto policy (29 Dec 2026): verification_checks is the legal
-- audit trail of every automated check — keep it append-only in practice.
create table if not exists public.verification_checks (
  id uuid primary key default gen_random_uuid(),
  driver_id uuid not null,
  reference text,
  trigger text,
  outcome text not null,
  checks jsonb not null default '[]'::jsonb,
  blockers jsonb not null default '[]'::jsonb,
  ambiguities jsonb not null default '[]'::jsonb,
  policy jsonb not null default '{}'::jsonb,
  created_at timestamptz not null default now()
);
create index if not exists idx_verification_checks_driver
  on public.verification_checks(driver_id, created_at desc);

create table if not exists public.dispatch_offers (
  id uuid primary key default gen_random_uuid(),
  job_id uuid not null,
  driver_id uuid not null,
  reference text,
  rank integer not null default 1,
  status text not null default 'offered',
  distance_miles double precision,
  created_at timestamptz not null default now(),
  expires_at timestamptz,
  responded_at timestamptz
);
create index if not exists idx_dispatch_offers_job
  on public.dispatch_offers(job_id, created_at);

create table if not exists public.staff_queue (
  id uuid primary key default gen_random_uuid(),
  kind text not null,
  reason text not null,
  job_id uuid,
  driver_id uuid,
  status text not null default 'open',
  created_at timestamptz not null default now(),
  resolved_at timestamptz
);
create index if not exists idx_staff_queue_status
  on public.staff_queue(status, created_at desc);

create table if not exists public.operator_notifications (
  id uuid primary key default gen_random_uuid(),
  driver_id uuid not null,
  kind text not null,
  message text not null,
  created_at timestamptz not null default now(),
  read_at timestamptz
);
create index if not exists idx_operator_notifications_driver
  on public.operator_notifications(driver_id, created_at desc);

create table if not exists public.legal_log (
  id uuid primary key default gen_random_uuid(),
  kind text not null,
  title text not null,
  details text not null default '',
  raised_by text,
  reference text,
  status text not null default 'open',
  received_at timestamptz not null default now(),
  deadline date,
  escalate_to_mario boolean not null default false,
  notes text not null default '',
  created_at timestamptz not null default now(),
  updated_at timestamptz
);
create index if not exists idx_legal_log_status
  on public.legal_log(status, deadline);

create table if not exists public.chat_transcripts (
  id uuid primary key default gen_random_uuid(),
  account_id uuid,
  role text not null,
  reference text,
  job_id uuid,
  user_message text not null,
  assistant_reply text not null,
  intent text,
  created_at timestamptz not null default now()
);
create index if not exists idx_chat_transcripts_account
  on public.chat_transcripts(account_id, created_at desc);

alter table public.verification_checks enable row level security;
alter table public.dispatch_offers enable row level security;
alter table public.staff_queue enable row level security;
alter table public.operator_notifications enable row level security;
alter table public.legal_log enable row level security;
alter table public.chat_transcripts enable row level security;
-- No public policies: the backend connects with the secret key (bypasses RLS).

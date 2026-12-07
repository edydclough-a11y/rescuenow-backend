-- Rescue Now v1.3.0: public operator self-registration log.
-- Run once in Supabase (Allied-recovery-db, auevpwujhrtgjtnemdmp) before or
-- with the v1.3.0 deploy. The backend tolerates a missing table (sign-ups
-- still create the pending driver), but the admin list needs it.
create table if not exists public.operator_signups (
  id uuid primary key default gen_random_uuid(),
  driver_id uuid references public.users(id) on delete set null,
  reference text not null unique,
  status text not null default 'pending_verification'
    check (status in ('pending_verification','approved','rejected')),
  details jsonb not null default '{}'::jsonb,
  created_at timestamptz not null default now(),
  updated_at timestamptz
);
create index if not exists idx_operator_signups_created on public.operator_signups(created_at desc);
alter table public.operator_signups enable row level security;
-- No public policies: the backend connects with the secret key (bypasses RLS).

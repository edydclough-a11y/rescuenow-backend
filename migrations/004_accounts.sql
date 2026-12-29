-- Rescue Now: portal accounts for the customer / driver / staff interfaces.
-- Run once in Supabase (Allied-recovery-db, auevpwujhrtgjtnemdmp) BEFORE
-- deploying the build that serves /login, /account, /driver and /staff.
-- Passwords are stored only as PBKDF2-HMAC-SHA256 hashes (see main.py).
-- Staff accounts are seeded from the STAFF_EMAIL / STAFF_PASSWORD env vars
-- at startup — there is no public staff sign-up.
create table if not exists public.accounts (
  id uuid primary key default gen_random_uuid(),
  email text not null unique,
  phone text,
  name text,
  password_hash text not null,
  role text not null check (role in ('customer','driver','staff')),
  user_id uuid references public.users(id) on delete set null,
  created_at timestamptz not null default now(),
  updated_at timestamptz
);
create index if not exists idx_accounts_user on public.accounts(user_id);
alter table public.accounts enable row level security;
-- No public policies: the backend connects with the secret key (bypasses RLS).

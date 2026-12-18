-- Rescue Now: adverse-weather uplift audit columns on quotes (18 Dec 2026).
-- Run once in Supabase (Allied-recovery-db, auevpwujhrtgjtnemdmp) BEFORE
-- deploying the backend build that writes these columns — the quotes
-- insert includes them and will fail until they exist. The combined
-- uplift amount itself stays in the existing uplift_pence column; these
-- columns record how much of it was weather and why.
alter table public.quotes add column if not exists weather_uplift_pence integer not null default 0;
alter table public.quotes add column if not exists weather_reason text;
alter table public.quotes add column if not exists weather_trigger text;

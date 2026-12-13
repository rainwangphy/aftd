import AFTD.Prelude

/-!
# migration_job_units

Topic: online_algorithms   Node: b1799bb02d0e

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2 (digits of the light jobs).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. migration_job_units job, for job = (t, l, c) : ℕ × ℕ × ℕ, is 1 if t = 0 (a single), 3 if t = 1 (a triple) and 0 otherwise: the number of units of a light job, 0 for big jobs.
-/

/-- Units of a job: 1 for a single, 3 for a triple, 0 for a big job. -/
def migration_job_units (job : ℕ × ℕ × ℕ) : ℕ := if job.1 = 0 then 1 else if job.1 = 1 then 3 else 0

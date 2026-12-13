import AFTD.Prelude

/-!
# migration_job_extra

Topic: online_algorithms   Node: abc6d1550644

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2 (digits of the light jobs).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. migration_job_extra job, for job = (t, l, c), is 1 if t = 1 (a triple) and 0 otherwise: the extra of a job of I.
-/

/-- Extra of a job: 1 for a triple, 0 otherwise. -/
def migration_job_extra (job : ℕ × ℕ × ℕ) : ℕ := if job.1 = 1 then 1 else 0

import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationPhi

/-!
# migration_job_offset

Topic: online_algorithms   Node: 88be8fd37d28

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2 (digits of the light jobs).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. migration_job_offset job, for job = (t, l, c), is migration_phi l if t = 0, migration_phi (l - 1) + 2 * migration_phi l if t = 1, and 0 otherwise: the offset of a light job, 0 for big jobs.
-/

/-- Offset of a job: φ_l for the single a_l, φ_{l-1} + 2φ_l for the triple b_l, 0 for a big job. -/
def migration_job_offset (job : ℕ × ℕ × ℕ) : ℕ := if job.1 = 0 then migration_phi job.2.1 else if job.1 = 1 then migration_phi (job.2.1 - 1) + 2 * migration_phi job.2.1 else 0

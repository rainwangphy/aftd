import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationScale
import AFTD.Kb.Tcs.MigrationPhi
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationLevelUnits
import AFTD.Kb.Tcs.MigrationLevelOffset
import AFTD.Kb.Tcs.MigrationLevelBudget

/-!
# migration_job_size

Topic: online_algorithms   Node: 48c184c15c6e

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2; the triple encoding of jobs is a local design choice.

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. migration_job_size k job, for k : ℕ and job : ℕ × ℕ × ℕ with job = (t, l, c), is: migration_scale k + 5 * migration_phi l if t = 0 (single a_l, size A + 5φ_l); 3 * migration_scale k + 5 * (migration_phi (l - 1) + 2 * migration_phi l) + 1 if t = 1 (triple b_l); and otherwise migration_T k - (migration_level_units k l * migration_scale k + 5 * migration_level_offset k l + migration_level_budget k l) (big job g_l, size T - u_l A - 5Φ_l - e_l, natural subtraction). The copy index c does not matter.
-/

/-- Size of the job (t, l, c): single a_l, triple b_l or big job g_l of the Theorem 3 instance. -/
def migration_job_size (k : ℕ) (job : ℕ × ℕ × ℕ) : ℕ := if job.1 = 0 then migration_scale k + 5 * migration_phi job.2.1 else if job.1 = 1 then 3 * migration_scale k + 5 * (migration_phi (job.2.1 - 1) + 2 * migration_phi job.2.1) + 1 else migration_T k - (migration_level_units k job.2.1 * migration_scale k + 5 * migration_level_offset k job.2.1 + migration_level_budget k job.2.1)

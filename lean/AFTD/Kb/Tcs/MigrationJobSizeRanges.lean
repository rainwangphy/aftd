import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobSize
import AFTD.Kb.Tcs.MigrationScale
import AFTD.Kb.Tcs.MigrationLevelBudget
import AFTD.Kb.Tcs.MigrationLevelOffset
import AFTD.Kb.Tcs.MigrationPhi
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationLevelUnits

/-!
# migration_job_size_ranges

Topic: online_algorithms   Node: 6844619ccb74

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 4 (N3).

For k ≥ 2 and every job = (t, l, c) in migration_jobs k, with A = migration_scale k: if t = 0 then A ≤ size < 2A; if t = 1 then 3A < size < 4A; if t = 2 then 8A + 2 ≤ size ≤ 13A, where size = migration_job_size k job.
-/

/-- Lemma 4 (N3): singles have size in [A, 2A), triples in (3A, 4A), big jobs in [8A+2, 13A]. -/
theorem migration_job_size_ranges (k : ℕ) (hk : 2 ≤ k) (job : ℕ × ℕ × ℕ) (hjob : job ∈ migration_jobs k) :
    (job.1 = 0 → migration_scale k ≤ migration_job_size k job ∧ migration_job_size k job < 2 * migration_scale k) ∧
    (job.1 = 1 → 3 * migration_scale k < migration_job_size k job ∧ migration_job_size k job < 4 * migration_scale k) ∧
    (job.1 = 2 → 8 * migration_scale k + 2 ≤ migration_job_size k job ∧ migration_job_size k job ≤ 13 * migration_scale k) := by
  simp only [migration_jobs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjob
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hjob
  unfold migration_job_size migration_scale migration_T migration_level_units migration_level_offset migration_level_budget migration_phi
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [h, if_true]; omega
  · simp only [h]; simp only [show (1:ℕ) ≠ 0 by omega, if_false, if_true]; omega
  · simp only [h]; simp only [show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, if_false]
    split_ifs <;> omega

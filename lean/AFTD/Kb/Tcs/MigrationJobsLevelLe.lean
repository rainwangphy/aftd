import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobsMemIff

/-!
# migration_jobs_level_le

Topic: online_algorithms   Node: 8b7bc025bc38

Provenance: helper lemma. Unfolding lemma for migration_jobs (PR-2490, arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2).

If (t, l, c) ∈ migration_jobs k then l ≤ k.
-/

/-- Every job of the instance has level at most k. -/
theorem migration_jobs_level_le (k t l c : ℕ) (h : (t, l, c) ∈ migration_jobs k) : l ≤ k := by
  rw [migration_jobs_mem_iff] at h; omega

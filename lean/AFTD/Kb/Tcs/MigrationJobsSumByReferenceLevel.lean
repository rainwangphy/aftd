import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobsSumByLevel

/-!
# migration_jobs_sum_by_reference_level

Topic: online_algorithms   Node: f0b4509dbe01

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 5 (a) for the assignment S, as a summation identity.

For f : ℕ → ℕ → ℕ and k : ℕ, the sum over the jobs (t, l, c) of migration_jobs (k + 1) of f t l equals ∑_{l < k} 2^l · (f 0 l + 2 · f 1 (l + 2) + f 2 (l + 1)) + 2^k · (f 0 k + 2 · f 0 (k + 1) + f 2 (k + 1)): the jobs are grouped as in the reference assignment S of Table 3, the 2^l machines of the inner level l + 1 holding a_l, two b_{l+2} and g_{l+1}, and the 2^k leaves holding a_k, two a_{k+1} and g_{k+1}.
-/

/-- Sums over the instance, grouped by the levels of the reference assignment S. -/
theorem migration_jobs_sum_by_reference_level (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ job ∈ migration_jobs (k + 1), f job.1 job.2.1 =
      ∑ l ∈ Finset.range k, 2 ^ l * (f 0 l + 2 * f 1 (l + 2) + f 2 (l + 1)) +
        2 ^ k * (f 0 k + 2 * f 0 (k + 1) + f 2 (k + 1)) := by
  rw [migration_jobs_sum_by_level, show k + 2 = k + 1 + 1 from rfl, Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k,
    Finset.sum_range_succ (fun l => 2 ^ l * f 2 (l + 1)) k]
  have h : ∑ l ∈ Finset.range k, 2 ^ l * (f 0 l + 2 * f 1 (l + 2) + f 2 (l + 1)) =
      ∑ l ∈ Finset.range k, 2 ^ l * f 0 l + ∑ l ∈ Finset.range k, 2 ^ (l + 1) * f 1 (l + 2) +
        ∑ l ∈ Finset.range k, 2 ^ l * f 2 (l + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [h]; ring

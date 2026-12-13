import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobSize
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationPhi
import AFTD.Kb.Tcs.MigrationLevelUnits
import AFTD.Kb.Tcs.MigrationLevelOffset
import AFTD.Kb.Tcs.MigrationScale
import AFTD.Kb.Tcs.MigrationJobsSumByLevel
import AFTD.Kb.Tcs.MigrationLevelBudget

/-!
# migration_jobs_total_size

Topic: online_algorithms   Node: 8e43a5ce410b

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 5 (c).

For k ≥ 2 the sum of migration_job_size k job over all jobs of migration_jobs k equals (2 ^ k - 1) * migration_T k - 1.
-/

theorem in1956_geom (k c : ℕ) : ∑ l ∈ Finset.range k, 2 ^ l * c = (2 ^ k - 1) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_mul]
    congr 1
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]; omega

theorem in1956_fin (sa sb sg x y z W V R : ℕ) (h1 : sa + sb + sg + 1 = W) (h2 : x + y + z = V) (h3 : R = W + V) :
    sa + x + y + sb + (sg + z) = R - 1 := by omega

theorem in1956_inner_level (k l : ℕ) (hl : l < k) :
    migration_job_size (k + 1) (0, l, 0) + 2 * migration_job_size (k + 1) (1, l + 2, 0) +
      migration_job_size (k + 1) (2, l + 1, 0) + (if l = 0 then 1 else 0) = migration_T (k + 1) := by
  unfold migration_job_size migration_level_units migration_level_offset migration_level_budget migration_scale migration_T migration_phi
  dsimp only
  simp +decide only [↓reduceIte]
  split_ifs <;> omega

theorem in1956_leaf_level (k : ℕ) (hk : 1 ≤ k) :
    migration_job_size (k + 1) (0, k, 0) + 2 * migration_job_size (k + 1) (0, k + 1, 0) +
      migration_job_size (k + 1) (2, k + 1, 0) = migration_T (k + 1) := by
  unfold migration_job_size migration_level_units migration_level_offset migration_level_budget migration_scale migration_T migration_phi
  dsimp only
  simp +decide only [↓reduceIte]
  omega

theorem in1956_total_size (k : ℕ) (hk : 1 ≤ k) :
    ∑ job ∈ migration_jobs (k + 1), migration_job_size (k + 1) job = (2 ^ (k + 1) - 1) * migration_T (k + 1) - 1 := by
  have h0 : ∑ job ∈ migration_jobs (k + 1), migration_job_size (k + 1) job =
      ∑ job ∈ migration_jobs (k + 1), (fun t l => migration_job_size (k + 1) (t, l, 0)) job.1 job.2.1 :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  have hS := migration_jobs_sum_by_level (fun t l => migration_job_size (k + 1) (t, l, 0)) k
  beta_reduce at hS h0
  have e1 : ∑ l ∈ Finset.range (k + 2), 2 ^ l * migration_job_size (k + 1) (0, l, 0) =
      ∑ l ∈ Finset.range k, 2 ^ l * migration_job_size (k + 1) (0, l, 0) + 2 ^ k * migration_job_size (k + 1) (0, k, 0) +
        2 ^ (k + 1) * migration_job_size (k + 1) (0, k + 1, 0) := by
    rw [show k + 2 = k + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
  have e3 : ∑ l ∈ Finset.range (k + 1), 2 ^ l * migration_job_size (k + 1) (2, l + 1, 0) =
      ∑ l ∈ Finset.range k, 2 ^ l * migration_job_size (k + 1) (2, l + 1, 0) + 2 ^ k * migration_job_size (k + 1) (2, k + 1, 0) :=
    Finset.sum_range_succ _ _
  have hite : ∑ l ∈ Finset.range k, 2 ^ l * (if l = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk) (fun b _ hb => by simp [hb])]
    simp
  have hinner : ∑ l ∈ Finset.range k, 2 ^ l * migration_job_size (k + 1) (0, l, 0) +
      ∑ l ∈ Finset.range k, 2 ^ (l + 1) * migration_job_size (k + 1) (1, l + 2, 0) +
      ∑ l ∈ Finset.range k, 2 ^ l * migration_job_size (k + 1) (2, l + 1, 0) + 1 = (2 ^ k - 1) * migration_T (k + 1) := by
    have h := Finset.sum_congr (s₁ := Finset.range k) rfl (fun l hl =>
      show 2 ^ l * migration_job_size (k + 1) (0, l, 0) + 2 ^ (l + 1) * migration_job_size (k + 1) (1, l + 2, 0) +
        2 ^ l * migration_job_size (k + 1) (2, l + 1, 0) + 2 ^ l * (if l = 0 then 1 else 0) = 2 ^ l * migration_T (k + 1) from by
        rw [← in1956_inner_level k l (Finset.mem_range.mp hl)]; ring)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hite, in1956_geom] at h
    exact h
  have hleaf : 2 ^ k * migration_job_size (k + 1) (0, k, 0) + 2 ^ (k + 1) * migration_job_size (k + 1) (0, k + 1, 0) +
      2 ^ k * migration_job_size (k + 1) (2, k + 1, 0) = 2 ^ k * migration_T (k + 1) := by
    rw [← in1956_leaf_level k hk]; ring
  have hpow : (2 ^ (k + 1) - 1) * migration_T (k + 1) = (2 ^ k - 1) * migration_T (k + 1) + 2 ^ k * migration_T (k + 1) := by
    rw [← Nat.add_mul]
    congr 1
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]; omega
  rw [h0, hS, e1, e3]
  exact in1956_fin _ _ _ _ _ _ _ _ _ hinner hleaf hpow

/-- Lemma 5(c): p(I) = mT − 1. -/
theorem migration_jobs_total_size (k : ℕ) (hk : 2 ≤ k) :
    ∑ job ∈ migration_jobs k, migration_job_size k job = (2 ^ k - 1) * migration_T k - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact in1956_total_size j (by omega)

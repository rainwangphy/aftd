import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobSize
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationJobUnits
import AFTD.Kb.Tcs.MigrationJobOffset
import AFTD.Kb.Tcs.MigrationJobExtra
import AFTD.Kb.Tcs.MigrationLevelUnits
import AFTD.Kb.Tcs.MigrationLevelOffset
import AFTD.Kb.Tcs.MigrationLevelBudget
import AFTD.Kb.Tcs.MigrationOneBigJobPerMachine
import AFTD.Kb.Tcs.MigrationJobsSumByReferenceLevel
import AFTD.Kb.Tcs.MigrationJobsMemIff
import AFTD.Kb.Tcs.MigrationPhi
import AFTD.Kb.Tcs.MigrationScale
import AFTD.Kb.Tcs.C

/-!
# migration_normal_form_units_offsets

Topic: online_algorithms   Node: 1b301c2e0fc6

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 6 (ii) and (iii), in sum form over the unique big job of the machine (covers δ = 0 and δ = 1; the job x only adds to the load).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. An assignment is a function σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1); the load of machine M is the sum of migration_job_size k job over the jobs of migration_jobs k with σ job = M. Let k ≥ 2 and let every machine have load at most migration_T k + 1. Then for every machine M, with sums over the jobs of migration_jobs k on M and 'big jobs on M' meaning those with t = 2: (1) the sum of migration_job_units job over the jobs on M equals the sum of migration_level_units k l over the big jobs (2, l, c) on M; (2) the sum of migration_job_offset job over the jobs on M equals the sum of migration_level_offset k l over the big jobs on M; (3) the load of M plus the sum of migration_level_budget k l over the big jobs on M equals migration_T k plus the sum of migration_job_extra job over the jobs on M. Since M holds exactly one big job g_i, this says: the light jobs on a level-i machine have exactly u_i units and total offset exactly Φ_i, and the load is T - e_i + (total extra).
-/

theorem in1956_job_decomp (k : ℕ) (hk : 2 ≤ k) (job : ℕ × ℕ × ℕ) (hjob : job ∈ migration_jobs k) :
    migration_job_size k job + (if job.1 = 2 then migration_level_units k job.2.1 * migration_scale k +
        5 * migration_level_offset k job.2.1 + migration_level_budget k job.2.1 else 0) =
      migration_job_units job * migration_scale k + 5 * migration_job_offset job + migration_job_extra job +
        (if job.1 = 2 then migration_T k else 0) := by
  obtain ⟨t, l, c⟩ := job
  rw [migration_jobs_mem_iff] at hjob
  unfold migration_job_size migration_job_units migration_job_offset migration_job_extra migration_level_units
    migration_level_offset migration_level_budget migration_scale migration_T migration_phi
  dsimp only
  rcases hjob with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
  · simp +decide only [↓reduceIte]
    try omega
  · simp +decide only [↓reduceIte]
    try omega
  · simp +decide only [↓reduceIte]
    split_ifs <;> omega

theorem in1956_level_small (k i : ℕ) (hk : 2 ≤ k) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    5 * migration_level_offset k i + migration_level_budget k i + 1 < migration_scale k ∧ migration_level_budget k i ≤ 3 := by
  unfold migration_level_offset migration_level_budget migration_scale migration_phi
  split_ifs <;> omega

theorem in1956_units_total (j : ℕ) :
    ∑ job ∈ migration_jobs (j + 1), migration_job_units job =
      ∑ job ∈ migration_jobs (j + 1), (if job.1 = 2 then migration_level_units (j + 1) job.2.1 else 0) := by
  have e1 := migration_jobs_sum_by_reference_level (fun t (_ : ℕ) => if t = 0 then 1 else if t = 1 then 3 else 0) j
  have e2 := migration_jobs_sum_by_reference_level (fun t l => if t = 2 then migration_level_units (j + 1) l else 0) j
  refine (Eq.trans (b := _) e1 ?_).trans e2.symm
  simp +decide only [↓reduceIte]
  congr 1
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' := Finset.mem_range.mp hl
    have hu : migration_level_units (j + 1) (l + 1) = 7 := by
      unfold migration_level_units; rw [if_neg (by omega)]
    simp [hu]
  · have hu : migration_level_units (j + 1) (j + 1) = 3 := by
      unfold migration_level_units; rw [if_pos rfl]
    simp [hu]

theorem in1956_offset_total (j : ℕ) :
    ∑ job ∈ migration_jobs (j + 1), migration_job_offset job =
      ∑ job ∈ migration_jobs (j + 1), (if job.1 = 2 then migration_level_offset (j + 1) job.2.1 else 0) := by
  have e1 := migration_jobs_sum_by_reference_level (fun t l => if t = 0 then migration_phi l else if t = 1 then migration_phi (l - 1) + 2 * migration_phi l else 0) j
  have e2 := migration_jobs_sum_by_reference_level (fun t l => if t = 2 then migration_level_offset (j + 1) l else 0) j
  refine (Eq.trans (b := _) e1 ?_).trans e2.symm
  simp +decide only [↓reduceIte]
  congr 1
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' := Finset.mem_range.mp hl
    unfold migration_level_offset
    rw [if_neg (by omega)]
    simp only [Nat.add_sub_cancel, show l + 2 - 1 = l + 1 from by omega, show l + 1 + 1 = l + 2 from rfl]
    ring
  · unfold migration_level_offset
    rw [if_pos rfl]
    simp only [Nat.add_sub_cancel]
    ring

theorem in1956_fiber_total {m : ℕ} (J : Finset (ℕ × ℕ × ℕ)) (σ : ℕ × ℕ × ℕ → Fin m) (F : ℕ × ℕ × ℕ → ℕ) :
    ∑ N : Fin m, ∑ job ∈ J.filter (fun job => σ job = N), F job = ∑ job ∈ J, F job :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) F

theorem in1956_big_as_ite {m : ℕ} (J : Finset (ℕ × ℕ × ℕ)) (σ : ℕ × ℕ × ℕ → Fin m) (N : Fin m) (F : ℕ × ℕ × ℕ → ℕ) :
    ∑ job ∈ J.filter (fun job => σ job = N ∧ job.1 = 2), F job =
      ∑ job ∈ J.filter (fun job => σ job = N), (if job.1 = 2 then F job else 0) := by
  rw [← Finset.sum_filter, Finset.filter_filter]

theorem in1956_star (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1)) (N : Fin (2 ^ k - 1))
    (hone : ((migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2)).card = 1) :
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_size k job +
      ((∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_units k job.2.1) * migration_scale k +
        5 * ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_offset k job.2.1 +
        ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_budget k job.2.1) =
      (∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_units job) * migration_scale k +
        5 * ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_offset job +
        ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_extra job + migration_T k := by
  have h := Finset.sum_congr (s₁ := (migration_jobs k).filter (fun job => σ job = N)) rfl
    (fun job hj => in1956_job_decomp k hk job (Finset.mem_filter.mp hj).1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← in1956_big_as_ite, ← in1956_big_as_ite, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, hone, one_smul] at h
  exact h

/-- Lemma 6 (ii), (iii): on a level-i machine the light jobs have exactly u_i units and offset Φ_i; the load is T − e_i + extras. -/
theorem migration_normal_form_units_offsets (k : ℕ) (hk : 2 ≤ k)
    (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1)
    (M : Fin (2 ^ k - 1)) :
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_units job =
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2), migration_level_units k job.2.1 ∧
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_offset job =
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2), migration_level_offset k job.2.1 ∧
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job +
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2), migration_level_budget k job.2.1 =
      migration_T k + ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_extra job := by
  classical
  have hone := migration_one_big_job_per_machine k hk σ hσ
  have hstar := fun N => in1956_star k hk σ N (hone N)
  -- the level of the big job on each machine is small
  have hsmall : ∀ N : Fin (2 ^ k - 1),
      5 * (∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_offset k job.2.1) +
        (∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_budget k job.2.1) + 1 <
          migration_scale k ∧
      (∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_budget k job.2.1) ≤ 3 := by
    intro N
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hone N)
    have hgm : g ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2) := by
      rw [hg]; exact Finset.mem_singleton_self g
    rw [Finset.mem_filter] at hgm
    obtain ⟨t, l, c⟩ := g
    have hmem := (migration_jobs_mem_iff k t l c).mp hgm.1
    have ht : t = 2 := hgm.2.2
    rw [hg, Finset.sum_singleton, Finset.sum_singleton]
    exact in1956_level_small k l hk (by omega) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  -- units
  have hUle : ∀ N : Fin (2 ^ (j + 1) - 1),
      ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N), migration_job_units job ≤
        ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_units (j + 1) job.2.1 := by
    intro N
    by_contra hcon
    have h1 := Nat.mul_le_mul_right (migration_scale (j + 1)) (Nat.succ_le_of_lt (not_le.mp hcon))
    rw [Nat.succ_mul] at h1
    have h2 := hstar N
    have h3 := hσ N
    have h4 := (hsmall N).1
    omega
  have hUsum : ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N), migration_job_units job =
      ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_units (j + 1) job.2.1 := by
    rw [in1956_fiber_total, in1956_units_total, ← in1956_fiber_total _ σ]
    exact Finset.sum_congr rfl (fun N _ => (in1956_big_as_ite _ σ N (fun job => migration_level_units (j + 1) job.2.1)).symm)
  have hU := fun N => (Finset.sum_eq_sum_iff_of_le (fun N _ => hUle N)).mp hUsum N (Finset.mem_univ N)
  -- offsets
  have hOle : ∀ N : Fin (2 ^ (j + 1) - 1),
      ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N), migration_job_offset job ≤
        ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_offset (j + 1) job.2.1 := by
    intro N
    have h2 := hstar N
    rw [hU N] at h2
    have h3 := hσ N
    have h4 := (hsmall N).2
    omega
  have hOsum : ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N), migration_job_offset job =
      ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N ∧ job.1 = 2), migration_level_offset (j + 1) job.2.1 := by
    rw [in1956_fiber_total, in1956_offset_total, ← in1956_fiber_total _ σ]
    exact Finset.sum_congr rfl (fun N _ => (in1956_big_as_ite _ σ N (fun job => migration_level_offset (j + 1) job.2.1)).symm)
  have hO := fun N => (Finset.sum_eq_sum_iff_of_le (fun N _ => hOle N)).mp hOsum N (Finset.mem_univ N)
  refine ⟨hU M, hO M, ?_⟩
  have h2 := hstar M
  rw [hU M, hO M] at h2
  omega

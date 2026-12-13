import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationBigJobsCard
import AFTD.Kb.Tcs.MigrationJobsLevelLe
import AFTD.Kb.Tcs.MigrationJobsMemIff
import AFTD.Kb.Tcs.C

/-!
# migration_jobs_card

Topic: online_algorithms   Node: eebb45ac82fc

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), caption of Table 2.

For k ≥ 1 the set migration_jobs k has exactly 4 * 2 ^ k - 4 elements.
-/

theorem in1956_type_card_step (t k n : ℕ)
    (hstep : ∀ c, (t, k + 1, c) ∈ migration_jobs (k + 1) ↔ c < n)
    (hold : ∀ l c, l ≤ k → ((t, l, c) ∈ migration_jobs (k + 1) ↔ (t, l, c) ∈ migration_jobs k)) :
    ((migration_jobs (k + 1)).filter (fun job => job.1 = t)).card =
      ((migration_jobs k).filter (fun job => job.1 = t)).card + n := by
  have hset : (migration_jobs (k + 1)).filter (fun job => job.1 = t) =
      (migration_jobs k).filter (fun job => job.1 = t) ∪ (Finset.range n).image (fun c => (t, k + 1, c)) := by
    ext ⟨t', l, c⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, ht⟩
      subst ht
      by_cases hl : l = k + 1
      · subst hl
        exact Or.inr ⟨c, (hstep c).mp h, rfl, rfl, rfl⟩
      · have := migration_jobs_level_le _ _ _ _ h
        exact Or.inl ⟨(hold l c (by omega)).mp h, rfl⟩
    · rintro (⟨h, ht⟩ | ⟨c', hc', h1, h2, h3⟩)
      · subst ht
        exact ⟨(hold l c (migration_jobs_level_le _ _ _ _ h)).mpr h, rfl⟩
      · subst h1 h2 h3
        exact ⟨(hstep c').mpr hc', rfl⟩
  have hdisj : Disjoint ((migration_jobs k).filter (fun job => job.1 = t))
      ((Finset.range n).image (fun c => (t, k + 1, c))) := by
    rw [Finset.disjoint_left]
    rintro ⟨t', l, c⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
    obtain ⟨c', -, -, h3, -⟩ := h2
    have := migration_jobs_level_le _ _ _ _ h1.1
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (by
    intro a b hab
    simpa using hab), Finset.card_range]

theorem in1956_single_card (k : ℕ) : ((migration_jobs k).filter (fun job => job.1 = 0)).card = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [in1956_type_card_step 0 k (2 ^ (k + 1)) (by
        intro c; rw [migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · exact h.2.2
          · omega
          · omega
        · intro h; exact Or.inl ⟨rfl, le_rfl, h⟩)
      (by
        intro l c hl; rw [migration_jobs_mem_iff, migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inl ⟨rfl, hl, h.2.2⟩
          · omega
          · omega
        · rintro (h | h | h)
          · exact Or.inl ⟨rfl, by omega, h.2.2⟩
          · omega
          · omega), ih]
    have := Nat.one_le_two_pow (n := k + 1)
    rw [pow_succ 2 (k + 1)]; omega

theorem in1956_triple_card (k : ℕ) : ((migration_jobs (k + 1)).filter (fun job => job.1 = 1)).card = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [in1956_type_card_step 1 (k + 1) (2 ^ (k + 1)) (by
        intro c; rw [migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · omega
          · have h4 : c < 2 ^ (k + 1 + 1 - 1) := h.2.2.2
            simpa using h4
          · omega
        · intro h; exact Or.inr (Or.inl ⟨rfl, by omega, le_rfl, by simpa using h⟩))
      (by
        intro l c hl; rw [migration_jobs_mem_iff, migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · omega
          · exact Or.inr (Or.inl ⟨rfl, h.2.1, hl, h.2.2.2⟩)
          · omega
        · rintro (h | h | h)
          · omega
          · exact Or.inr (Or.inl ⟨rfl, h.2.1, by omega, h.2.2.2⟩)
          · omega), ih]
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ 2 (k + 1), pow_succ 2 k]; omega

/-- The instance I has 4·2^k − 4 jobs. -/
theorem migration_jobs_card (k : ℕ) (hk : 1 ≤ k) : (migration_jobs k).card = 4 * 2 ^ k - 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmap : ∀ job ∈ migration_jobs (j + 1), job.1 ∈ Finset.range 3 := by
    rintro ⟨t, l, c⟩ h
    rw [migration_jobs_mem_iff] at h
    simp only [Finset.mem_range]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    in1956_single_card, in1956_triple_card, migration_big_jobs_card]
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ 2 (j + 1), pow_succ 2 j]; omega

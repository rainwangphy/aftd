import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobsMemIff
import AFTD.Kb.Tcs.MigrationJobsLevelLe
import AFTD.Kb.Tcs.C

/-!
# migration_jobs_sum_by_level

Topic: online_algorithms   Node: 16e72f7fc111

Provenance: helper lemma. Counting lemma for migration_jobs (PR-2490, arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2); the tool for the totals of Lemma 5 (c).

For f : ℕ → ℕ → ℕ and k : ℕ, the sum over the jobs (t, l, c) of migration_jobs (k + 1) of f t l equals ∑_{l < k+2} 2^l · f 0 l + ∑_{l < k} 2^(l+1) · f 1 (l + 2) + ∑_{l < k+1} 2^l · f 2 (l + 1): a quantity depending only on the type and level of a job is summed level by level with the numbers of copies 2^l (singles a_l), 2^(l-1) (triples b_l, l ≥ 2) and 2^(l-1) (big jobs g_l, l ≥ 1).
-/

theorem in1956_type_sum_step (t k n : ℕ) (F : ℕ × ℕ × ℕ → ℕ)
    (hstep : ∀ c, (t, k + 1, c) ∈ migration_jobs (k + 1) ↔ c < n)
    (hold : ∀ l c, l ≤ k → ((t, l, c) ∈ migration_jobs (k + 1) ↔ (t, l, c) ∈ migration_jobs k)) :
    ∑ job ∈ (migration_jobs (k + 1)).filter (fun job => job.1 = t), F job =
      ∑ job ∈ (migration_jobs k).filter (fun job => job.1 = t), F job + ∑ c ∈ Finset.range n, F (t, k + 1, c) := by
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
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (by
    intro a _ b _ hab
    simpa using hab)]

theorem in1956_single_sum (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ job ∈ (migration_jobs k).filter (fun job => job.1 = 0), f job.1 job.2.1 =
      ∑ l ∈ Finset.range (k + 1), 2 ^ l * f 0 l := by
  induction k with
  | zero =>
    have h0 : (migration_jobs 0).filter (fun job => job.1 = 0) = {(0, 0, 0)} := by decide
    rw [h0]; simp
  | succ k ih =>
    rw [in1956_type_sum_step 0 k (2 ^ (k + 1)) _ (by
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
          · omega), ih, Finset.sum_range_succ _ (k + 1)]
    simp

theorem in1956_triple_sum (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ job ∈ (migration_jobs (k + 1)).filter (fun job => job.1 = 1), f job.1 job.2.1 =
      ∑ l ∈ Finset.range k, 2 ^ (l + 1) * f 1 (l + 2) := by
  induction k with
  | zero =>
    have h0 : (migration_jobs 1).filter (fun job => job.1 = 1) = ∅ := by decide
    rw [h0]; simp
  | succ k ih =>
    rw [in1956_type_sum_step 1 (k + 1) (2 ^ (k + 1)) _ (by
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
          · omega), ih, Finset.sum_range_succ _ k]
    simp

theorem in1956_big_sum (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ job ∈ (migration_jobs k).filter (fun job => job.1 = 2), f job.1 job.2.1 =
      ∑ l ∈ Finset.range k, 2 ^ l * f 2 (l + 1) := by
  induction k with
  | zero =>
    have h0 : (migration_jobs 0).filter (fun job => job.1 = 2) = ∅ := by decide
    rw [h0]; simp
  | succ k ih =>
    rw [in1956_type_sum_step 2 k (2 ^ k) _ (by
        intro c; rw [migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · omega
          · omega
          · have h4 : c < 2 ^ (k + 1 - 1) := h.2.2.2
            simpa using h4
        · intro h; exact Or.inr (Or.inr ⟨rfl, by omega, le_rfl, by simpa using h⟩))
      (by
        intro l c hl; rw [migration_jobs_mem_iff, migration_jobs_mem_iff]
        constructor
        · rintro (h | h | h)
          · omega
          · omega
          · exact Or.inr (Or.inr ⟨rfl, h.2.1, hl, h.2.2.2⟩)
        · rintro (h | h | h)
          · omega
          · omega
          · exact Or.inr (Or.inr ⟨rfl, h.2.1, by omega, h.2.2.2⟩)), ih, Finset.sum_range_succ _ k]
    simp

/-- Sums over the instance of a quantity depending on type and level only, level by level. -/
theorem migration_jobs_sum_by_level (f : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ job ∈ migration_jobs (k + 1), f job.1 job.2.1 =
      ∑ l ∈ Finset.range (k + 2), 2 ^ l * f 0 l + ∑ l ∈ Finset.range k, 2 ^ (l + 1) * f 1 (l + 2) +
        ∑ l ∈ Finset.range (k + 1), 2 ^ l * f 2 (l + 1) := by
  have hmap : ∀ job ∈ migration_jobs (k + 1), job.1 ∈ Finset.range 3 := by
    rintro ⟨t, l, c⟩ h
    rw [migration_jobs_mem_iff] at h
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    in1956_single_sum, in1956_triple_sum, in1956_big_sum]

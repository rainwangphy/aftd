import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobsMemIff

/-!
# migration_big_jobs_card

Topic: online_algorithms   Node: 022b7cea471c

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2: the big job g_i has 2^(i-1) copies for 1 ≤ i ≤ k.

For every natural number k, the number of jobs (t, l, c) in migration_jobs k with t = 2 (the big jobs) is 2^k - 1, the number of machines.
-/

/-- The instance has exactly m = 2^k − 1 big jobs. -/
theorem migration_big_jobs_card (k : ℕ) : ((migration_jobs k).filter (fun job => job.1 = 2)).card = 2 ^ k - 1 := by
  induction k with
  | zero =>
    have h0 : (migration_jobs 0).filter (fun job => job.1 = 2) = ∅ := by
      ext ⟨t, l, c⟩
      simp only [Finset.mem_filter, migration_jobs_mem_iff, Finset.notMem_empty, iff_false]
      omega
    rw [h0]; rfl
  | succ k ih =>
    have hset : (migration_jobs (k + 1)).filter (fun job => job.1 = 2) =
        (migration_jobs k).filter (fun job => job.1 = 2) ∪ (Finset.range (2 ^ k)).image (fun c => ((2 : ℕ), k + 1, c)) := by
      ext ⟨t, l, c⟩
      simp only [Finset.mem_filter, migration_jobs_mem_iff, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h, ht⟩
        rcases h with h | h | h
        · omega
        · omega
        · obtain ⟨-, h1, h2, h3⟩ := h
          by_cases hl : l = k + 1
          · subst hl
            exact Or.inr ⟨c, by simpa using h3, ht.symm, rfl, rfl⟩
          · exact Or.inl ⟨Or.inr (Or.inr ⟨ht, h1, by omega, h3⟩), ht⟩
      · rintro (⟨h, ht⟩ | ⟨c', hc', h1, h2, h3⟩)
        · rcases h with h | h | h
          · omega
          · omega
          · exact ⟨Or.inr (Or.inr ⟨ht, h.2.1, by omega, h.2.2.2⟩), ht⟩
        · subst h1 h2 h3
          exact ⟨Or.inr (Or.inr ⟨rfl, by omega, le_rfl, by simpa using hc'⟩), rfl⟩
    have hdisj : Disjoint ((migration_jobs k).filter (fun job => job.1 = 2))
        ((Finset.range (2 ^ k)).image (fun c => ((2 : ℕ), k + 1, c))) := by
      rw [Finset.disjoint_left]
      rintro ⟨t, l, c⟩ h1 h2
      simp only [Finset.mem_filter, migration_jobs_mem_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
      obtain ⟨c', -, -, h3, -⟩ := h2
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ (by
      intro a b hab
      simpa using hab), Finset.card_range]
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]; omega

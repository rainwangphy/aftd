import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs

/-!
# migration_jobs_mem_iff

Topic: online_algorithms   Node: 9f309a51b4ac

Provenance: helper lemma. Unfolding lemma for migration_jobs (PR-2490, arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2).

For natural numbers k, t, l, c: (t, l, c) ∈ migration_jobs k if and only if (t = 0 and l ≤ k and c < 2^l) or (t = 1 and 2 ≤ l ≤ k and c < 2^(l-1)) or (t = 2 and 1 ≤ l ≤ k and c < 2^(l-1)).
-/

/-- Membership in the job set of the migration instance, without the bounding box. -/
theorem migration_jobs_mem_iff (k : ℕ) (t l c : ℕ) :
    (t, l, c) ∈ migration_jobs k ↔ (t = 0 ∧ l ≤ k ∧ c < 2 ^ l) ∨ (t = 1 ∧ 2 ≤ l ∧ l ≤ k ∧ c < 2 ^ (l - 1)) ∨
      (t = 2 ∧ 1 ≤ l ∧ l ≤ k ∧ c < 2 ^ (l - 1)) := by
  simp only [migration_jobs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h | h | h⟩
    · exact Or.inl ⟨h.1, by omega, h.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega, h.2.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, by omega, h.2.2⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
      exact ⟨⟨by omega, by omega, by omega⟩, Or.inl ⟨h1, h3⟩⟩
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show l - 1 ≤ k by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, Or.inr (Or.inl ⟨h1, h2, h4⟩)⟩
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show l - 1 ≤ k by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, Or.inr (Or.inr ⟨h1, h2, h4⟩)⟩

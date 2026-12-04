import AFTD.Prelude

/-!
# subtraction_condition_II_iff_subset_add

Topic: combinatorial_games   Node: 638fa701c26d

Provenance: helper lemma. arXiv:2612.03458 Theorem 2.2

Let n be a natural number, S ⊆ (Fin n → ℕ), and let A and B be subsets of Fin n → ℕ. Then every position in B has a move to a position in A (that is, ∀ b ∈ B, ∃ y ∈ A, ∃ s ∈ S, b = y + s) if and only if B ⊆ A + S.
-/

open scoped Pointwise in
/-- Condition (II) of Theorem 2.1 is equivalent to B ⊆ A + S. -/
theorem subtraction_condition_II_iff_subset_add {n : ℕ}
    (S : Set (Fin n → ℕ)) (A B : Set (Fin n → ℕ)) :
    (∀ b ∈ B, ∃ y ∈ A, ∃ s ∈ S, b = y + s) ↔ B ⊆ A + S := by
  simp_rw [Set.subset_def, Set.mem_add, eq_comm]

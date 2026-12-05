import AFTD.Prelude

/-!
# matroid_is_basis_sequence

Topic: combinatorics   Node: d5b8c65a4816

Provenance: formalization of a published result. Source: arXiv:2612.05473 Section 2

A sequence of subsets X : Fin k → Set α is a basis sequence of a matroid M if each X i is a base of M.
-/

/-- A sequence of subsets is a basis sequence of a matroid if each set is a base. -/
def matroid_is_basis_sequence {α : Type*} (M : Matroid α) {k : ℕ} (X : Fin k → Set α) : Prop := ∀ i, M.IsBase (X i)

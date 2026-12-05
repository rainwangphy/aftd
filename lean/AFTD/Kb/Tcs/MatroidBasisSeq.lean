import AFTD.Prelude

/-!
# matroid_basis_seq

Topic: combinatorics   Node: 0eaafaf9ec69

Provenance: formalization of a published result. Source: arXiv:2612.05473 Section 1

A basis sequence of length k in a matroid M is a sequence (X_1, ..., X_k) of bases of M.
-/

/-- A sequence of k bases in a matroid M. -/
def matroid_basis_seq {α : Type*} (M : Matroid α) (k : ℕ) (X : Fin k → Set α) : Prop :=
  ∀ i, M.IsBase (X i)

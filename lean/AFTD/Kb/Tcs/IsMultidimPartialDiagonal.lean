import AFTD.Prelude

/-!
# is_multidim_partial_diagonal

Topic: combinatorics   Node: bfd3161ff105

Provenance: formalization of a published result. Source: arXiv:2612.38702, Section 1

A subset s of cells of a d-dimensional matrix of order n is a partial diagonal of length ℓ if s has cardinality ℓ and every pair of distinct cells in s differ in all d coordinates.
-/

/-- A subset s of indices of a d-dimensional matrix of order n is a partial diagonal of length ℓ if s has cardinality ℓ and any two distinct indices in s differ in all d coordinates. -/
def is_multidim_partial_diagonal {d n : ℕ} (ℓ : ℕ) (s : Finset (Fin d → Fin n)) : Prop := s.card = ℓ ∧ ∀ α ∈ s, ∀ β ∈ s, α ≠ β → ∀ k : Fin d, α k ≠ β k

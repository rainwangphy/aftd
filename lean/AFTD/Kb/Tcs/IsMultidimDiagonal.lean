import AFTD.Prelude

/-!
# is_multidim_diagonal

Topic: combinatorics   Node: 944d3efe836a

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1

A subset s of indices of a d-dimensional matrix of order n is a diagonal if s has cardinality n and any two distinct indices in s differ in all d coordinates.
-/

/-- Predicate asserting that a subset of indices of a d-dimensional matrix of order n is a diagonal. -/
def is_multidim_diagonal {d n : ℕ} (s : Finset (Fin d → Fin n)) : Prop := s.card = n ∧ ∀ α ∈ s, ∀ β ∈ s, α ≠ β → ∀ k : Fin d, α k ≠ β k

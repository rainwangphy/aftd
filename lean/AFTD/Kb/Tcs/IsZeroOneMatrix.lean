import AFTD.Prelude

/-!
# is_zero_one_matrix

Topic: combinatorics   Node: 1d8399866ec6

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1 line 84

A real d-dimensional matrix A : (Fin d → Fin n) → ℝ of order n is a (0,1)-matrix if for every index α : Fin d → Fin n, the entry A α is equal to 0 or equal to 1.
-/

/-- A multidimensional matrix with real entries is a (0,1)-matrix if all its entries are 0 or 1. -/
def is_zero_one_matrix {d n : ℕ} (A : (Fin d → Fin n) → ℝ) : Prop := ∀ α, A α = 0 ∨ A α = 1

import AFTD.Prelude

/-!
# multidim_frobenius_norm_sq

Topic: combinatorics   Node: 633305c252e2

Provenance: formalization of a published result. Source: arXiv:2612.38702, Section 2

The squared Frobenius norm F(A) of a real d-dimensional matrix A of order n is the sum of the squares of all its entries.
-/

/-- The squared Frobenius norm F(A) of a d-dimensional matrix A of order n is the sum of the squares of its entries. -/
def multidim_frobenius_norm_sq {d n : ℕ} (A : (Fin d → Fin n) → ℝ) : ℝ := ∑ α : Fin d → Fin n, (A α) ^ 2

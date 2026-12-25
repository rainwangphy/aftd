import AFTD.Prelude

/-!
# is_zero_sum_multidim_matrix

Topic: combinatorics   Node: 7e2159b07fba

Provenance: formalization of a published result. Source: arXiv:2612.38702, Section 1

A real d-dimensional matrix B of order n is a zero-sum matrix if the entries in each line sum to 0.
-/

/-- A real d-dimensional matrix B of order n is a zero-sum matrix if the entries in every line sum to zero. -/
def is_zero_sum_multidim_matrix {d n : ℕ} (B : (Fin d → Fin n) → ℝ) : Prop := ∀ (k : Fin d) (α : Fin d → Fin n), ∑ x : Fin n, B (Function.update α k x) = 0

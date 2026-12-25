import AFTD.Prelude

/-!
# is_polystochastic

Topic: combinatorics   Node: bff5765464a9

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1 line 84

A nonnegative d-dimensional matrix A of order n is polystochastic if the entries in each line sum to 1.
-/

/-- A nonnegative multidimensional matrix is polystochastic if the entries in each line sum to 1. -/
def is_polystochastic {d n : ℕ} (A : (Fin d → Fin n) → ℝ) : Prop := (∀ α, 0 ≤ A α) ∧ (∀ (k : Fin d) (α : Fin d → Fin n), ∑ x : Fin n, A (Function.update α k x) = 1)

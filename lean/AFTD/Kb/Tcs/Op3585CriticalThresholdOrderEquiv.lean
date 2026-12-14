import AFTD.Prelude

/-!
# op_3585_critical_threshold_order_equiv

Topic: information   Node: b9e1b2d4af5c

Provenance: helper lemma. arXiv:2612.13851

For any real order p > 1 and positive threshold C > 0, the quadratic inequality p * (p - 1) ≤ C holds if and only if p ≤ (1 + Real.sqrt (1 + 4 * C)) / 2.
-/

/-- Equivalence between the product inequality p(p - 1) ≤ C and the critical order root for p > 1. -/
theorem op_3585_critical_threshold_order_equiv (p C : ℝ) (hp : 1 < p) (hC : 0 < C) :
    p * (p - 1) ≤ C ↔ p ≤ (1 / 2) * (1 + Real.sqrt (1 + 4 * C)) := by
  have h_lin : p ≤ (1 / 2) * (1 + Real.sqrt (1 + 4 * C)) ↔ 2 * p - 1 ≤ Real.sqrt (1 + 4 * C) := by
    constructor <;> intro <;> linarith
  have h_pos : 0 ≤ 2 * p - 1 := by linarith
  have h_Cpos : 0 ≤ 1 + 4 * C := by linarith
  have h_sqrt : 2 * p - 1 ≤ Real.sqrt (1 + 4 * C) ↔ (2 * p - 1) ^ 2 ≤ 1 + 4 * C :=
    Real.le_sqrt h_pos h_Cpos
  have h_alg : (2 * p - 1) ^ 2 ≤ 1 + 4 * C ↔ p * (p - 1) ≤ C := by
    have h_eq : (2 * p - 1) ^ 2 - (1 + 4 * C) = 4 * (p * (p - 1) - C) := by ring
    constructor
    · intro h
      have : 4 * (p * (p - 1) - C) ≤ 0 := by linarith
      linarith
    · intro h
      have : 4 * (p * (p - 1) - C) ≤ 0 := by linarith
      linarith
  rw [h_lin, h_sqrt, h_alg]

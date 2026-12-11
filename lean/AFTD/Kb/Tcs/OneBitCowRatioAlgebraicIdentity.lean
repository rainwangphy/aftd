import AFTD.Prelude

/-!
# one_bit_cow_ratio_algebraic_identity

Topic: online_algorithms   Node: dade28ac8047

Provenance: helper lemma. arXiv:2612.17040 Theorem 3.1

For r = 1 + √2, the geometric search coefficient 1 + r * (r + 1) / (r - 1) evaluates to 4 + 2 * √2.
-/

/-- Algebraic identity 1 + r(r+1)/(r-1) = 4 + 2√2 at r = 1 + √2. -/
lemma one_bit_cow_ratio_algebraic_identity :
    let r : ℝ := 1 + Real.sqrt 2
    1 + r * (r + 1) / (r - 1) = 4 + 2 * Real.sqrt 2 := by
  dsimp only
  have h_ne : 1 + Real.sqrt 2 - 1 ≠ 0 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_step : 1 + (1 + Real.sqrt 2) * (1 + Real.sqrt 2 + 1) / (1 + Real.sqrt 2 - 1) = 4 + 2 * Real.sqrt 2 ↔
      (1 + Real.sqrt 2) * (1 + Real.sqrt 2 + 1) / (1 + Real.sqrt 2 - 1) = 3 + 2 * Real.sqrt 2 := by
    constructor <;> intro <;> linarith
  rw [h_step, div_eq_iff h_ne]
  linear_combination -hs2

import AFTD.Prelude

/-!
# graph_indep_tradeoff_branch_mono

Topic: graphs   Node: 1f970208674f

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

For nonnegative real coordinates, x + y exp(−x/y) is nondecreasing in each input, with real division totalized at zero.
-/

theorem graph_indep_tradeoff_branch_mono {x y X Y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y) :
    x + y * Real.exp (-(x / y)) ≤ X + Y * Real.exp (-(X / Y)) := by
  have hz := hx.trans hX
  rcases hy.eq_or_lt with h|hy
  · subst y
    simp only [zero_mul,add_zero]
    exact hX.trans (le_add_of_nonneg_right (mul_nonneg hY (Real.exp_pos _).le))
  have hy' := hy.trans_le hY
  have he : Real.exp (-(x / y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx hy.le))
  have he' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x-X)/y))
    (Real.exp_pos (-(x / y))).le
  rw [← Real.exp_add, show -(x / y) + (x-X)/y = -(X / y) by ring] at he'
  have h₁ := mul_le_mul_of_nonneg_left he' hy.le
  rw [← mul_assoc, mul_comm y, mul_assoc, mul_add, mul_div_cancel₀ _ hy.ne', mul_one] at h₁
  have h₂ : Real.exp (-(X / y)) ≤ Real.exp (-(X / Y)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hz hy hY))
  have h₃ := mul_le_mul hY h₂ (Real.exp_pos _).le hy'.le
  linarith only [h₁,h₃,mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr he)]

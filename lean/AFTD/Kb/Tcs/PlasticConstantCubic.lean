import AFTD.Prelude
import AFTD.Kb.Tcs.PlasticConstant

/-!
# plastic_constant_cubic

Topic: information   Node: 9955e9e5aa0e

Provenance: formalization of a published result. Source: arXiv:2612.27233, Proposition III.3

The plastic constant rho satisfies plastic_constant^3 - plastic_constant - 1 = 0.
-/

/-- The plastic constant rho satisfies the cubic equation rho^3 - rho - 1 = 0. -/
theorem plastic_constant_cubic : plastic_constant ^ 3 - plastic_constant - 1 = 0 := by
  unfold plastic_constant
  set a : ℝ := (9 + Real.sqrt 69) / 18
  set b : ℝ := (9 - Real.sqrt 69) / 18
  set x : ℝ := a ^ (1 / 3 : ℝ)
  set y : ℝ := b ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := by
    rw [show a = (9 + Real.sqrt 69) / 18 from rfl]
    positivity
  have hb : 0 ≤ b := by
    rw [show b = (9 - Real.sqrt 69) / 18 from rfl]
    have h : Real.sqrt 69 ≤ 9 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 9 by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have hx3 : x ^ 3 = a := by
    rw [show x = a ^ (1 / 3 : ℝ) from rfl]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul ha]
    norm_num
  have hy3 : y ^ 3 = b := by
    rw [show y = b ^ (1 / 3 : ℝ) from rfl]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hb]
    norm_num
  have hx_nonneg : 0 ≤ x := by
    rw [show x = a ^ (1 / 3 : ℝ) from rfl]
    exact Real.rpow_nonneg ha _
  have hy_nonneg : 0 ≤ y := by
    rw [show y = b ^ (1 / 3 : ℝ) from rfl]
    exact Real.rpow_nonneg hb _
  have hxy_nonneg : 0 ≤ x * y := mul_nonneg hx_nonneg hy_nonneg
  have hsum : x ^ 3 + y ^ 3 = 1 := by
    rw [hx3, hy3]
    rw [show a = (9 + Real.sqrt 69) / 18 from rfl,
        show b = (9 - Real.sqrt 69) / 18 from rfl]
    ring
  have hxycube : (x * y) ^ 3 = (1 / 3 : ℝ) ^ 3 := by
    rw [mul_pow, hx3, hy3]
    rw [show a = (9 + Real.sqrt 69) / 18 from rfl,
        show b = (9 - Real.sqrt 69) / 18 from rfl]
    have hs : (Real.sqrt 69) ^ 2 = (69 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hs]
  have hxy : x * y = 1 / 3 := by
    exact (pow_left_inj₀ hxy_nonneg (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).mp hxycube
  change (x + y) ^ 3 - (x + y) - 1 = 0
  calc
    (x + y) ^ 3 - (x + y) - 1 = (x ^ 3 + y ^ 3 + 3 * (x * y) * (x + y)) - (x + y) - 1 := by ring
    _ = 0 := by rw [hsum, hxy]; ring

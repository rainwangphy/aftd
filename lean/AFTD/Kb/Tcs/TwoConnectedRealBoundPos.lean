import AFTD.Prelude

/-!
# two_connected_real_bound_pos

Topic: graphs   Node: 45000a69851b

Provenance: helper lemma. arXiv:2612.39670, Proof of Lemma 2.1

For any real number c ≥ √3 and any integer n ≥ 4, the expression c * √n - 1 - 2 * (n - 1) / (c * √n) is strictly positive.
-/

/-- Strict positivity of the lower bound on the neighborhood intersection count for c ≥ √3 and n ≥ 4. -/
theorem two_connected_real_bound_pos (c : ℝ) (n : ℕ)
    (hc : Real.sqrt 3 ≤ c) (hn : 4 ≤ n) :
    0 < c * Real.sqrt (n : ℝ) - 1 - 2 * ((n : ℝ) - 1) / (c * Real.sqrt (n : ℝ)) := by
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := Real.sqrt (n : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by
    rw [hxdef, show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt hnr
  have hxpos : 0 < x := by linarith
  have hcpos : 0 < c := by
    have h3pos : (0 : ℝ) < Real.sqrt 3 := by
      rw [Real.sqrt_pos]
      norm_num
    linarith
  have hs : 0 < c * x := mul_pos hcpos hxpos
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by norm_num [Real.sqrt_lt']
  have hsqrt3_le_one : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt3_mul_x_gt_one : (1 : ℝ) < Real.sqrt 3 * x := by nlinarith
  have hxeq : x * x = (n : ℝ) := by
    rw [hxdef]
    exact Real.mul_self_sqrt (by positivity)
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := by
    rw [Real.mul_self_sqrt (by norm_num)]
  have hmon : 0 ≤ c * x * (c * x) - c * x
      - (Real.sqrt 3 * x * (Real.sqrt 3 * x) - Real.sqrt 3 * x) := by
    have hdiff : c * x * (c * x) - c * x
        - (Real.sqrt 3 * x * (Real.sqrt 3 * x) - Real.sqrt 3 * x)
        = (c * x - Real.sqrt 3 * x) * (c * x + Real.sqrt 3 * x - 1) := by ring
    rw [hdiff]
    apply mul_nonneg
    · nlinarith
    · nlinarith
  have hpos2 : 0 < x * x - Real.sqrt 3 * x + 2 := by
    have hxge : Real.sqrt 3 ≤ x := by linarith
    have hmul : 0 ≤ x * (x - Real.sqrt 3) := mul_nonneg hxpos.le (by linarith)
    nlinarith
  have hkey1 : 0 < c * x * (c * x) - c * x - 2 * ((n : ℝ) - 1) := by
    rw [← hxeq]
    have hdecomp : c * x * (c * x) - c * x - 2 * (x * x - 1)
        = (c * x * (c * x) - c * x
            - (Real.sqrt 3 * x * (Real.sqrt 3 * x) - Real.sqrt 3 * x))
          + (x * x - Real.sqrt 3 * x + 2)
          + (Real.sqrt 3 * x * (Real.sqrt 3 * x) - 3 * x * x) := by ring
    have hzero : Real.sqrt 3 * x * (Real.sqrt 3 * x) - 3 * x * x = 0 := by
      nlinarith
    rw [hdecomp, hzero, add_zero]
    linarith
  have hkey : 0 < c * x * (c * x - 1) - 2 * ((n : ℝ) - 1) := by
    have : c * x * (c * x - 1) - 2 * ((n : ℝ) - 1)
        = c * x * (c * x) - c * x - 2 * ((n : ℝ) - 1) := by ring
    rw [this]
    exact hkey1
  have hfield : c * x - 1 - 2 * ((n : ℝ) - 1) / (c * x)
      = (c * x * (c * x - 1) - 2 * ((n : ℝ) - 1)) / (c * x) := by
    field_simp [ne_of_gt hs]
  rw [hxdef] at hs hfield
  rw [hfield]
  exact div_pos hkey hs

import AFTD.Prelude

/-!
# water_filling_greedy_slack_two_cases

Topic: approximation   Node: 23b9b2281104

Provenance: helper lemma. Stability and two-pool prefix comparison for OP-2336, using the quadratic slack from arXiv:2611.30731 Section 3.

The quadratic slack in the normalized greedy load analysis controls the square of the last length below two. At or above two it controls both the squared distance to 1+sqrt(2) and the squared discrepancy between the last length and the final excess load.
-/

theorem water_filling_greedy_slack_two_cases (x l : ℝ) (hx : 0 ≤ x) (hxl : x ≤ l) :
    let v := Real.sqrt 2
    let D := x*(v-x)+(v-1)/2*l^2+(v+1)/2*(max (l-v) 0)^2
    (l < 2 → l^2 ≤ 100*D) ∧
    (2 ≤ l → (l-(1+v))^2/3 + (l-x)^2/4 ≤ D) := by
  dsimp only
  set v := Real.sqrt 2
  have vsq : v^2 = 2 := Real.sq_sqrt (by norm_num)
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have vlo : 7/5 ≤ v := by nlinarith
  have vhi : v ≤ 3/2 := by nlinarith
  have hl : 0 ≤ l := hx.trans hxl
  have hid : x*(v-x)+(v-1)/2*l^2+(v+1)/2*(l-v)^2 =
      (v-1)*(l-(1+v))^2 + (l-x)*(l+x-v) := by
    linear_combination (l - 1/2 - v/2) * vsq
  constructor
  · intro hlt
    by_cases h : l ≤ v
    · rw [max_eq_right (by linarith : l-v ≤ 0)]
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ v-x),
        mul_nonneg (sub_nonneg.mpr vlo) (sq_nonneg l)]
    · rw [max_eq_left (by linarith : 0 ≤ l-v), hid]
      have hsq : l^2 ≤ 25*(l-(1+v))^2 := by
        have := mul_nonneg (show 0 ≤ 5*(1+v-l)-l by linarith) (show 0 ≤ 5*(1+v-l)+l by linarith)
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (show 0 ≤ l+x-v by linarith),
        mul_nonneg (sub_nonneg.mpr vlo) (sq_nonneg (l-(1+v)))]
  · intro hge
    rw [max_eq_left (by linarith : 0 ≤ l-v), hid]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (show 0 ≤ l+x-v-(l-x)/4 by linarith),
      mul_nonneg (sub_nonneg.mpr vlo) (sq_nonneg (l-(1+v)))]

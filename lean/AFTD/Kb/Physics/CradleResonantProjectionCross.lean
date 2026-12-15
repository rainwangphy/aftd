import AFTD.Prelude

/-!
# cradle_resonant_projection_cross

Topic: classical_mechanics   Node: 9b35c21b839e

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For real x≠y with x(1+t²)=y(1+u²), if 2(x−y)C=(xt−yu)ab, then 2(t+u)C=(tu−1)ab.
-/

theorem cradle_resonant_projection_cross {x y t u a b C : ℝ}
    (ne : x ≠ y) (com : x*(1+t^2)=y*(1+u^2)) (wr : 2*(x-y)*C=(x*t-y*u)*a*b) :
    2*(t+u)*C=(t*u-1)*a*b := by
  have h1 : (x - y) * (2 * (t + u) * C) = (x - y) * ((t * u - 1) * a * b) := by
    linear_combination (t + u) * wr + a * b * com
  have h2 : x - y ≠ 0 := sub_ne_zero.mpr ne
  exact mul_left_cancel₀ h2 h1

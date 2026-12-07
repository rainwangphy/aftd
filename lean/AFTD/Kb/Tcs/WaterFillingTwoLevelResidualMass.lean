import AFTD.Prelude

/-!
# water_filling_two_level_residual_mass

Topic: approximation   Node: 0b2707061c81

Provenance: helper lemma. Stability and two-pool prefix comparison for OP-2336, using the quadratic slack from arXiv:2611.30731 Section 3.

Testing a quadratic lower bound at two levels v-h and v+h controls the residual load imbalance at v.
-/

theorem water_filling_two_level_residual_mass (v h T B K m g Z : ℝ) (hh : 0 < h)
    (hminus : 2*(v-h)*(T-B) - (m-K)*(v-h)^2 + Z ≤ g)
    (hplus : 2*(v+h)*(T-B) - (m-K)*(v+h)^2 + Z ≤ g) :
    2*h*|T-B-v*(m-K)| ≤ g - (2*v*(T-B)-(m-K)*v^2+Z) + (m-K)*h^2 := by
  rw [← abs_of_pos (show 0 < 2*h by positivity), ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hminus], by linarith only [hplus]⟩

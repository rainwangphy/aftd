import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3440_layer_interpolation

Topic: graphs   Node: 18fe9a5bbf67

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

For nonnegative integer counts with a≥2, suppose p≥2w and p+u≥y+w. When l≥2 require al≤y+(a−1)w. When l>0 require w>0 or p≥2. Then 2al≤ap+2u.
-/

theorem op3440_layer_interpolation (a u y w l p : ℕ) (ha : 2 ≤ a)
    (h1 : 2*w ≤ p) (h2 : y+w ≤ p+u)
    (h3 : 2 ≤ l → a*l ≤ y+w*(a-1))
    (h4 : 0 < l → 0 < w ∨ 2 ≤ p) :
    2*a*l ≤ a*p+2*u := by
  by_cases h : 2 ≤ l
  · have h5 := Nat.mul_le_mul_left (a-2) h1
    have h6 : a = a-2+2 := by omega
    have h7 : a-1 = a-2+1 := by omega
    nlinarith only [h2,h3 h,h5,congrArg (· * p) h6,congrArg (w * ·) h7]
  by_cases he : l = 0
  · simp [he]
  have hp : 2 ≤ p := by have := h4 (by omega); omega
  rw [show l = 1 by omega]
  nlinarith only [Nat.mul_le_mul_left a hp,Nat.zero_le u]

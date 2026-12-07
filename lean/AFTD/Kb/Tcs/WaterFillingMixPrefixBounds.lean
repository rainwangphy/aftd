import AFTD.Prelude

/-!
# water_filling_mix_prefix_bounds

Topic: approximation   Node: ee09a8394d5b

Provenance: helper lemma. Stability and two-pool prefix comparison for OP-2336, using the quadratic slack from arXiv:2611.30731 Section 3.

A fixed small convex combination strictly improves a prefix bound if the second assignment improves on every nearly tight prefix and stays bounded everywhere.
-/

theorem water_filling_mix_prefix_bounds {a b u e d K : ℝ}
    (he : 0 < e) (hd : 0 < d) (hK : 1 ≤ K) (heK : e ≤ K/2)
    (ha : a ≤ u) (hb : b ≤ u+K)
    (hnear : u-e < a → b ≤ u-d) :
    (1-e/(2*K))*a + (e/(2*K))*b ≤ u - min (e/4) (e*d/(2*K)) := by
  have hk : 0 < K := by linarith
  have he2 : 0 ≤ e/(2*K) := by positivity
  have he3 : e/(2*K) ≤ 1/2 := by rw [div_le_iff₀ (by positivity : 0 < 2*K)]; linarith
  rcases le_or_gt a (u-e) with hfar | hclose
  · have hh := mul_le_mul_of_nonneg_left hfar (by linarith : 0 ≤ 1-e/(2*K))
    have hh' := mul_le_mul_of_nonneg_left hb he2
    have hid : e/(2*K)*K = e/2 := by field_simp
    have hsmall := mul_le_mul_of_nonneg_right he3 he.le
    have ht : e/(2*K) ≤ 1/4 := by rw [div_le_iff₀ (by positivity : 0 < 2*K)]; linarith
    nlinarith [min_le_left (e/4) (e*d/(2*K)), mul_le_mul_of_nonneg_right ht he.le]
  · have hh := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-e/(2*K))
    have hh' := mul_le_mul_of_nonneg_left (hnear hclose) he2
    have hid : e*d/(2*K) = e/(2*K)*d := by ring
    nlinarith [min_le_right (e/4) (e*d/(2*K))]

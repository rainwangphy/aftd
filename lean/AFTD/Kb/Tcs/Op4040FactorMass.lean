import AFTD.Prelude

/-!
# op4040_factor_mass

Topic: combinatorics   Node: 665ea1782283

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

For positive U,V,M with M at most the harmonic mean of U and V, multiplying (U+c)(V+c) by M² gives at most UV(M+c)² for every nonnegative c.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Real Filter Topology

theorem op4040_factor_mass (U V M c : ℝ) (hu : 0 < U) (hv : 0 < V) (hm : 0 < M)
    (hc : 0 ≤ c) (h : M*(U+V) ≤ 2*U*V) :
    (U+c)*(V+c)*M^2 ≤ U*V*(M+c)^2 := by
  have b : M^2 ≤ U*V := by
    have e := pow_le_pow_left₀ (by positivity) h 2
    have z := mul_nonneg (sq_nonneg M) (sq_nonneg (U-V))
    apply le_of_mul_le_mul_left _ (show 0 < 4*U*V by positivity)
    linarith only [e,z]
  have a := mul_le_mul_of_nonneg_right h (mul_nonneg hm.le hc)
  have q := mul_le_mul_of_nonneg_right b (sq_nonneg c)
  linarith only [a,q]

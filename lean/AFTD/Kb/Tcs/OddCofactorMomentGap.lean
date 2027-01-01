import AFTD.Prelude

/-!
# odd_cofactor_moment_gap

Topic: graphs   Node: e2b7a025c41d

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For reals t,X,Y,Z,O with t, tX and tY all at least 2, O nonnegative, O+Z=tZ and O≤t+Z, one has Z−XYO≤t−2.
-/

theorem odd_cofactor_moment_gap {t X Y Z O : ℝ} (ht : 2 ≤ t)
    (hX : 2 ≤ t*X) (hY : 2 ≤ t*Y) (ho : 0 ≤ O)
    (he : O + Z = t*Z) (hc : O ≤ t + Z) : Z - X*Y*O ≤ t-2 := by
  have h4 : 4 ≤ t*t*(X*Y) := by
    have h := mul_le_mul hX hY (by norm_num) (by linarith)
    linarith only [h]
  have h1 : (t-2)*Z ≤ t := by linarith only [he,hc]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht)
  have h3 := mul_le_mul_of_nonneg_right (show t ≤ t*t by nlinarith) (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ (show 0 < t*t by nlinarith)
  linarith only [h2,h3,he,mul_le_mul_of_nonneg_right h4 ho]

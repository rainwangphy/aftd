import AFTD.Prelude

/-!
# coloring_profile_lower_endpoint

Topic: information   Node: 4cb64f3a4497

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For natural t,k, positive real u and 0 ≤ y ≤ r with 0 < r < 1, assume kr ≤ 1 and tr < k u^(t−k). Then ty < k (1−(r−y))^k u^(t−k).
-/

theorem coloring_profile_lower_endpoint
    {t k : ℕ} {u r y : ℝ} (hu : 0 < u) (hr : 0 < r) (hr' : r < 1)
    (hy : 0 ≤ y) (hle : y ≤ r) (hk : (k : ℝ)*r ≤ 1)
    (hstart : (t : ℝ)*r < k*u^(t-k)) :
    (t : ℝ)*y < k*(1-(r-y))^k*u^(t-k) := by
  have hd : 0 < 1-(r-y) := by linarith
  have hf : 1-(k : ℝ)*(r-y) ≤ (1-(r-y))^k := by
    have hh := one_add_mul_le_pow (show -2 ≤ -(r-y) by linarith) k
    simpa only [sub_eq_add_neg,mul_neg] using hh
  have hl : y ≤ r*(1-(r-y))^k := by
    linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hle),
      mul_le_mul_of_nonneg_left hf hr.le]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t),
    mul_lt_mul_of_pos_right hstart (pow_pos hd k)]

import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorDirectBand

/-!
# coloring_profile_dense_grid

Topic: information   Node: 509ec56f48f2

Provenance: helper lemma. Two affine bounds for the continuous factor limit in OP-3937, arXiv:2612.27023, Conjecture VII.14.

For M in [1,7], (1−(M−1)/(t−1))^(t−1) is nondecreasing on natural t≥23.
-/

set_option maxHeartbeats 2000000
lemma ColoringDense.grid_power {n m : ℕ} (hn : 0 < n) (hm : n ≤ m)
    {a : ℝ} (ha : a ≤ n) :
    (1-a/n)^n ≤ (1-a/m)^m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := hn'.trans_le hm'
  have h0 : 0 ≤ 1-a/n := sub_nonneg.mpr ((div_le_one hn').mpr ha)
  have h1 : 0 ≤ 1-a/m := sub_nonneg.mpr ((div_le_one hm0).mpr (ha.trans hm'))
  have hh := one_add_mul_self_le_rpow_one_add (show -1 ≤ -(a/m) by linarith)
    ((one_le_div hn').mpr hm')
  rw [show 1+((m : ℝ)/n) * -(a/m) = 1-a/n by field_simp; ring,← sub_eq_add_neg] at hh
  have hpow := pow_le_pow_left₀ h0 hh n
  rw [← Real.rpow_mul_natCast h1,div_mul_cancel₀ _ hn'.ne',Real.rpow_natCast] at hpow
  exact hpow

theorem coloring_profile_dense_grid {t J : ℕ} {M : ℝ}
    (ht : 23 ≤ t) (htj : t ≤ J) (hm : 1 ≤ M) (hm' : M ≤ 7) :
    (1-(M-1)/((t:ℝ)-1))^(t-1) ≤ (1-(M-1)/((J:ℝ)-1))^(J-1) := by
  have h : (23:ℝ) ≤ t := by exact_mod_cast ht
  have H := ColoringDense.grid_power (n:=t-1) (m:=J-1) (by omega) (by omega)
    (a:=M-1) (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
  rwa [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at H

import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorDirectPower

/-!
# coloring_profile_dense_power

Topic: information   Node: 529c0ceb4841

Provenance: helper lemma. Two affine bounds for the continuous factor limit in OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥23 and 3/5≤p with tp^(t−1)=1 and tR=t(1−p)+p+1/10000<t, at 1≤M≤tR, the reciprocal of t times the (t−1)st power of Q=(1−R)t/(t−M) is bounded above by 6000/5999 times (1−(M−1)/(t−1))^(t−1).
-/

theorem coloring_profile_dense_power {t : ℕ} {p R M : ℝ}
    (ht : 23 ≤ t) (hp : 3/5 ≤ p) (he : t*p^(t-1)=1)
    (hT : t*R=t*(1-p)+p+1/10000) (hr : R < 1)
    (hm : 1 ≤ M) (hm' : M ≤ t*R) :
    1 ≤ 6000/5999*(1-(M-1)/((t:ℝ)-1))^(t-1) *
       (t*((1-R)*t/(t-M))^(t-1)) := by
  have ht' : (23:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hMt : M < t := hm'.trans_lt (mul_lt_of_lt_one_right ht0 hr)
  have ht1 : 0 < (t : ℝ)-1 := by linarith
  have ht2 : 0 < (t : ℝ)-M := by linarith
  let u := 1-(M-1)/((t : ℝ)-1)
  let w := 1-(1/6000)/((t : ℝ)-1)
  have hu : 0 < u := by
    unfold u
    rw [sub_pos,div_lt_iff₀ ht1]
    linarith
  have hw : 0 < w := by
    unfold w
    rw [sub_pos,div_lt_iff₀ ht1]
    linarith
  have hp0 : 0 < p := by linarith
  have hlow : 1-1/6000 ≤ w^(t-1) := by
    have hu' : -2 ≤ -((1/6000)/((t : ℝ)-1)) := by unfold w at hw; linarith
    have h := one_add_mul_le_pow hu' (t-1)
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,mul_neg,
      mul_div_cancel₀ _ ht1.ne',← sub_eq_add_neg,← sub_eq_add_neg] at h
    exact h
  have hq : p*w ≤ (1-R)*t/(t-M)*u := by
    have huu : u = ((t : ℝ)-M)/(t-1) := by unfold u; field_simp; ring
    rw [huu,← mul_div_assoc,div_mul_cancel₀ _ ht2.ne',le_div_iff₀ ht1,mul_assoc]
    have hww : w*((t : ℝ)-1) = t-1-1/6000 := by unfold w; field_simp
    rw [hww]
    linarith only [hT,hp]
  have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hp0 hw).le hq (t-1)) ht0.le
  rw [mul_pow,mul_pow,← mul_assoc,he,one_mul,← mul_assoc] at hh
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 5999/6000 by norm_num)
  unfold u at hh
  linarith only [hh,hlow]

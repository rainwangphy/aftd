import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect

/-!
# coloring_profile_factor_direct_power

Topic: information   Node: 1dc1c3f91e6f

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let t≥4, p≥3/5, tp^(t−1)=1, R<1 and tR=t(1−p)+p+1/10000. Then M<t((1−R)t/(t−M))^(t−1) for 51/50≤M≤23/20.
-/

theorem coloring_profile_factor_direct_power {t : ℕ} {p R M : ℝ}
    (ht : 4 ≤ t) (hp : 3/5 ≤ p) (he : t*p^(t-1)=1)
    (hT : t*R=t*(1-p)+p+1/10000) (hr : R < 1)
    (hm : 51/50 ≤ M) (hm' : M ≤ 23/20) :
    M < t*((1-R)*t/(t-M))^(t-1) := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have ht1 : 0 < (t : ℝ)-1 := by linarith
  have ht2 : 0 < (t : ℝ)-51/50 := by linarith
  let u := 1-(1/50)/((t : ℝ)-1)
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
  have hupp : u^(t-1) ≤ Real.exp (-(1/50)) := by
    have h1 := pow_le_pow_left₀ hu.le
      (show u ≤ Real.exp (-((1/50)/((t : ℝ)-1))) by
        unfold u; linarith only [Real.add_one_le_exp (-((1/50)/((t : ℝ)-1)))]) (t-1)
    rwa [← Real.exp_nat_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,mul_neg,
      mul_div_cancel₀ _ ht1.ne'] at h1
  have hcross : 51/50*u^(t-1) < w^(t-1) :=
    (mul_le_mul_of_nonneg_left hupp (by norm_num : (0 : ℝ) ≤ 51/50)).trans_lt
      ((show 51/50*Real.exp (-(1/50)) < 1-1/6000 by num_ineq).trans_le hlow)
  have hq : p*w ≤ (1-R)*t/(t-51/50)*u := by
    have huu : u = ((t : ℝ)-51/50)/(t-1) := by unfold u; field_simp; ring
    rw [huu,← mul_div_assoc,div_mul_cancel₀ _ ht2.ne',le_div_iff₀ ht1,mul_assoc]
    have hww : w*((t : ℝ)-1) = t-1-1/6000 := by unfold w; field_simp
    rw [hww]
    linarith only [hT,hp]
  have h0 : 51/50 < t*((1-R)*t/(t-51/50))^(t-1) := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hp0 hw).le hq (t-1)) ht0.le
    rw [mul_pow,mul_pow,← mul_assoc,he,one_mul,← mul_assoc] at hh
    exact lt_of_mul_lt_mul_right (hcross.trans_le hh) (pow_pos hu _).le
  have h1 := (ColoringFactor.rising_power ht (by norm_num) hm (show M < t by linarith)
    (sub_pos.mpr hr)).2
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0 : ℝ) ≤ 51/50)
  linarith only [mul_le_mul_of_nonneg_left h1 ht0.le,mul_lt_mul_of_pos_left h0
    (show 0 < M by linarith)]

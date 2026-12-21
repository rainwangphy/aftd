import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileLongScalar

/-!
# coloring_profile_factor_bridge

Topic: information   Node: 9d47e7b0477f

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For integers 2≤b<t with t≥4 put H=51/50 and assume 0≤e≤R, R>0, 0<q≤1−R+e, 0≤k, kH<1, tR>2 and 1/(tR−H)+k/(1−kH)<1. Suppose M≤min(H,be+(t−b)R), 1<2q²C and 1−kM≤t q^t C (1−k min(M,te)). Then 1<b q^b C.
-/

namespace ColoringFactor

lemma segment {q C b B : ℝ} (hb : 2 ≤ b) (hb' : b ≤ B)
    (h2 : 0 < Real.log 2 + 2*Real.log q + Real.log C)
    (hB : 0 < Real.log B + B*Real.log q + Real.log C) :
    0 < Real.log b + b*Real.log q + Real.log C := by
  rcases hb'.eq_or_lt with he|he
  · exact he.symm ▸ hB
  have hg : 0 < B-2 := by linarith
  let x := (B-b)/(B-2)
  have hx : 0 < x := div_pos (sub_pos.mpr he) hg
  have hy : 0 ≤ 1-x := sub_nonneg.mpr ((div_le_one hg).mpr (by linarith))
  have hh := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (by norm_num : (0:ℝ)<2))
    (Set.mem_Ioi.mpr (by linarith : 0 < B)) hx.le hy (by ring)
  have hpos := add_pos_of_pos_of_nonneg (mul_pos hx h2) (mul_nonneg hy hB.le)
  have hi : x*2+(1-x)*B = b := by unfold x; field_simp; ring
  simp only [smul_eq_mul,hi] at hh
  linarith only [hpos,hh,congrArg (fun u => u*Real.log q) hi]

lemma transfer {t B M v J u q k : ℝ}
    (hJ : 0 < J) (hu : 0 < u) (hk : 0 ≤ k) (hk' : k*(51/50) < 1)
    (hcut : 1/J + k/(1-k*(51/50)) < 1) (hq : 0 < q) (hqu : u ≤ 1-q)
    (_hv : 0 ≤ v) (hM : M ≤ 51/50) (hvm : v ≤ M) (hm : M-v ≤ (t-B)*u)
    (hB : J ≤ B*u) (hBt : B < t) :
    Real.log t + t*Real.log q + Real.log (1-k*v) <
    Real.log B + B*Real.log q + Real.log (1-k*M) := by
  have hb : 0 < B := pos_of_mul_pos_left (hJ.trans_le hB) hu.le
  have ht := hb.trans hBt
  have hm0 : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hM hk).trans_lt hk')
  have hv0 := hm0.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hvm hk) 1)
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht hb)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv0 hm0)
  have h3 := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div ht.ne' hb.ne'] at h1
  rw [Real.log_div hv0.ne' hm0.ne'] at h2
  let D := (t-B)*u
  have hD : 0 < D := mul_pos (sub_pos.mpr hBt) hu
  have h4 : t/B-1 ≤ 1/J*D := by
    rw [div_sub_one hb.ne',one_div,inv_mul_eq_div,div_le_div_iff₀ hb hJ]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hBt.le)]
  have h5 : (1-k*v)/(1-k*M)-1 ≤ k/(1-k*(51/50))*D := by
    rw [div_sub_one hm0.ne',div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hk') ?_
    · linarith only [mul_le_mul_of_nonneg_left hm hk]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hM hk) _
  have h6 : (t-B)*Real.log q ≤ -D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (show Real.log q ≤ -u by linarith only [hqu,h3])
      (sub_nonneg.mpr hBt.le)]
  linarith only [h1,h2,h4,h5,h6,mul_lt_mul_of_pos_right hcut hD]

end ColoringFactor

theorem coloring_profile_factor_bridge {t b : ℕ} (ht : 4 ≤ t)
    (hb : 2 ≤ b) (hbt : b < t) {R e q k M C : ℝ}
    (_hR : 0 < R) (he : 0 ≤ e) (_he' : e ≤ R)
    (hq : 0 < q) (hqu : R-e ≤ 1-q)
    (hk : 0 ≤ k) (hk' : k*(51/50) < 1) (hM : M ≤ 51/50)
    (hJ : 2 < (t : ℝ)*R) (hcut : 1/((t : ℝ)*R-51/50) + k/(1-k*(51/50)) < 1)
    (hm : M ≤ b*e+((t : ℝ)-b)*R)
    (h2 : 1 < 2*q^2*C)
    (hf : 1-k*M ≤ t*q^t*C*(1-k*min M (t*e))) :
    1 < b*q^b*C := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hbt' : (b : ℝ) < t := by exact_mod_cast hbt
  have hc := pos_of_mul_pos_right (zero_lt_one.trans h2) (by positivity)
  have hm0 : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hM hk).trans_lt hk')
  by_cases hh : M ≤ (t : ℝ)*e
  · rw [min_eq_left hh] at hf
    have hc1 : 1 ≤ (t : ℝ)*q^t*C :=
      le_of_mul_le_mul_right (by rw [one_mul]; exact hf) hm0
    let w := 1/C/(t : ℝ)
    have hw : (t : ℝ)*w = 1/C := mul_div_cancel₀ _ ht0.ne'
    have hlow := coloring_profile_long_scalar t 2 b (by decide) hb hbt q 1 w hq zero_lt_one
      (by unfold w; positivity)
      (by rw [hw,one_pow,mul_one,Nat.cast_ofNat,div_lt_iff₀ hc]; exact h2)
      (by unfold w; rw [div_le_iff₀ ht0,div_le_iff₀ hc,mul_comm (q^t)]; exact hc1)
    rw [hw,one_pow,mul_one,div_lt_iff₀ hc] at hlow
    exact hlow
  have hh := lt_of_not_ge hh
  let J := (t : ℝ)*R-51/50
  let u := R-e
  let B := max (b : ℝ) (J/u)
  have hJ0 : 0 < J := by unfold J; linarith
  have hu : 0 < u := by
    refine pos_of_mul_pos_right ?_ ht0.le
    unfold u
    linarith only [hh,hJ,hM]
  have hBu : J ≤ B*u := (div_le_iff₀ hu).mp (le_max_right _ _)
  have hBt : B < (t : ℝ) := max_lt hbt' ((div_lt_iff₀ hu).mpr (by
    unfold J u; linarith only [hh,hM]))
  have hcap : M-t*e ≤ ((t : ℝ)-B)*u := by
    unfold B
    rw [sub_mul,max_mul_of_nonneg _ _ hu.le,div_mul_cancel₀ _ hu.ne',le_sub_comm]
    apply max_le
    · unfold u
      linarith only [hm]
    unfold u J
    linarith only [hM]
  have htr := ColoringFactor.transfer hJ0 hu hk hk' hcut hq hqu
    (mul_nonneg ht0.le he) hM hh.le hcap hBu hBt
  rw [min_eq_right hh.le] at hf
  have hv := hm0.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hh.le hk) 1)
  have hf' := Real.log_le_log hm0 hf
  rw [Real.log_mul (by positivity) hv.ne',Real.log_mul (by positivity) hc.ne',
    Real.log_mul ht0.ne' (by positivity),Real.log_pow] at hf'
  have h2' := Real.log_lt_log zero_lt_one h2
  rw [Real.log_one,Real.log_mul (by positivity) hc.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at h2'
  rw [← Real.log_lt_log_iff zero_lt_one (by positivity),Real.log_one,Real.log_mul (by positivity) hc.ne',
    Real.log_mul hb0.ne' (by positivity),Real.log_pow]
  exact ColoringFactor.segment hb' (le_max_left _ (J/u)) h2' (by linarith only [htr,hf'])

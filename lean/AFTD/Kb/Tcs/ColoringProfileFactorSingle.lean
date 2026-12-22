import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.ColoringProfileDiscountTangent
import AFTD.Kb.Tcs.ColoringProfileDenseSegment
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_factor_single

Topic: information   Node: c07e0d6d03d1

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4 and c≥2, write R=cz, T=tR and p=tz/(1−R+z). Under the core tests, the stated endpoint inequalities, dM≤1, L≤min(1/2,1−1/p) and the transfer condition (d+1/(T−M))(1+M−p)<1 suffice for the factor test if M<T and M≤10.
-/

set_option maxHeartbeats 3000000
namespace ColoringSingle
lemma segment {q b B C L g D : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 2 ≤ b) (hb' : b < B)
    (hg : 0 ≤ g) (hd : 0 ≤ D)
    (h2 : (g+2*D)*Real.exp (-(2*Real.log q)) < 2*C+L)
    (hB : (g+B*D)*Real.exp (-(B*Real.log q)) ≤ B*C+L) :
    (g+b*D)*Real.exp (-(b*Real.log q)) < b*C+L := by
  have h := hb'
  have h2B : 0 < B-2 := by linarith
  let x := (B-b)/(B-2)
  have hx : 0 < x := div_pos (sub_pos.mpr h) h2B
  have hy : 0 ≤ 1-x := sub_nonneg.mpr ((div_le_one h2B).mpr (by linarith))
  have e : x*2+(1-x)*B=b := by unfold x; field_simp; ring
  have he := convexOn_exp.2 (Set.mem_univ (-(2*Real.log q))) (Set.mem_univ (-(B*Real.log q)))
    hx.le hy (by ring)
  simp only [smul_eq_mul] at he
  rw [show x*(-(2*Real.log q))+(1-x)*(-(B*Real.log q)) = -(b*Real.log q)
    by rw [← e]; ring] at he
  have hlo := Real.log_nonpos hq.le hq'
  have hm : Real.exp (-(2*Real.log q)) ≤ Real.exp (-(B*Real.log q)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonneg_of_nonpos h2B.le hlo])
  have hb0 : 0 ≤ b := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g+b*D)) ?_
  have hmain := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2 hx)
    (mul_le_mul_of_nonneg_left hB hy)
  rw [← e]
  linarith only [hmain, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.le hy) hd)
    h2B.le) (sub_nonneg.mpr hm)]

lemma square {t : ℕ} {p v q o L : ℝ} (ht : 4 ≤ t)
    (hp : 0 < p) (hv : p ≤ v) (hvt : v < t)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : 0 < o) (he : q*(t-v)=o*(t-p))
    (hL : 0 ≤ L) (hL' : L ≤ 1-1/p) :
    v/p*(1+L*t*(q-o)) ≤ (q/o)^(t-1) := by
  have ht0 := (hp.trans_le hv).trans hvt
  have ht1 : 0 < (t:ℝ)-p := by linarith
  have ht2 : 0 < (t:ℝ)-v := by linarith
  have e : q/o=1+(v-p)/((t:ℝ)-v) := by field_simp; linarith only [he]
  have hq0 : 0 ≤ (v-p)/((t:ℝ)-v) := div_nonneg (by linarith) ht2.le
  let u := (q/o)^(((t-1:ℕ):ℝ)/2)
  have hu : 1+((t:ℝ)-1)/2*((v-p)/(t-v)) ≤ u := by
    unfold u
    rw [e,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
    exact one_add_mul_self_le_rpow_one_add (by linarith) (by
      have : (4:ℝ) ≤ t := by exact_mod_cast ht
      linarith)
  have hu' : u^2 = (q/o)^(t-1) := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    rw [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  have h : 1/p+L*t/((t:ℝ)-p) ≤ ((t:ℝ)-1)/(t-p) := by
    field_simp
    field_simp at hL'
    linarith only [mul_le_mul_of_nonneg_left hL' ht0.le]
  have h1 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv)
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (show 0 ≤ (t:ℝ)-1 by linarith [show (4:ℝ) ≤ t by exact_mod_cast ht])
    ht2 (by linarith : (t:ℝ)-v ≤ t-p)) (sub_nonneg.mpr hv)
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div] at h1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at h2
  have h3 : q-o ≤ (v-p)/((t:ℝ)-p) := by
    rw [le_div_iff₀ ht1]
    linarith only [he,mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hv)]
  have h4 : v/p+(1+L*t*(q-o)) ≤ 2*u := by
    rw [show v/p=1+1*(v-p)/p by field_simp; ring]
    rw [← mul_div_assoc] at hu
    rw [show ((t:ℝ)-1)/2*(v-p)/((t:ℝ)-v)=(((t:ℝ)-1)*(v-p)/((t:ℝ)-v))/2 by ring] at hu
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ L*t by positivity)
    rw [← mul_div_assoc] at h5
    linarith only [h1,h2,h5,hu]
  have hqo : o ≤ q := (one_le_div ho).mp (by rw [e]; linarith)
  have h6 : 0 ≤ v/p+(1+L*t*(q-o)) := by
    have : 0 ≤ q-o := by linarith
    have : 0 < v := hp.trans_le hv
    positivity
  rw [← hu']
  linarith only [pow_le_pow_left₀ h6 h4 2,sq_nonneg (v/p-(1+L*t*(q-o)))]

end ColoringSingle

set_option maxHeartbeats 3000000
namespace ColoringSingle

lemma base {t : ℕ} {p v q o z a L : ℝ} (ht : 4 ≤ t)
    (hp : 0 < p) (hv : p ≤ v) (hvt : v < t)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : 0 < o) (he : q*(t-v)=o*(t-p))
    (hL : 0 ≤ L) (hL' : L ≤ 1-1/p)
    (hz : z ≤ o^t) (hpz : p*o=t*z) (ha : a-z=q-o) :
    1+L*z+t*(L*(a-z)) ≤ (t*(1/(v*q))+L)*q^t := by
  have hv0 := hp.trans_le hv
  have ht0 := hv0.trans hvt
  have h := square ht hp hv hvt hq hq1 ho he hL hL'
  have hoq : o ≤ q := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hvt)
    linarith only [he,mul_le_mul_of_nonneg_left hv ho.le]
  have h1 := mul_le_mul_of_nonneg_right h (pow_pos ho (t-1)).le
  rw [div_pow,div_mul_cancel₀ _ (pow_pos ho _).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
  have h3 : p ≤ (t:ℝ)*o^(t-1) := by
    apply le_of_mul_le_mul_right _ ho
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    exact hpz.trans_le (mul_le_mul_of_nonneg_left hz ht0.le)
  have h4 : 0 ≤ v/p*(1+L*t*(q-o)) := by
    have : 0 ≤ q-o := by linarith
    positivity
  have h5 : v*(1+L*t*(q-o)) ≤ (t:ℝ)*q^(t-1) := by
    have := mul_le_mul_of_nonneg_right h3 h4
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at this
    linarith only [this,h2]
  have h6 : 1+L*t*(q-o) ≤ t*(1/(v*q))*q^t := by
    rw [show q^t=q^(t-1)*q by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    linarith only [h5]
  rw [ha,add_mul]
  linarith only [h6,mul_le_mul_of_nonneg_left (hz.trans (pow_le_pow_left₀ ho.le hoq t)) hL]

lemma transfer {t : ℕ} {M v q Q T d B : ℝ}
    (ht : 0 < (t:ℝ)) (hm : v < M) (hmt : M < t) (hmT : M < T)
    (hv : 0 < v) (hq : 0 < q) (hQ : 0 < Q) (he : Q*(t-M)=q*(t-v))
    (hd : 0 ≤ d) (h : (d+1/(T-M))*(1+(M-v)) < 1)
    (hB : B*(T-v)=t*(T-M)) :
    (t:ℝ)*q^t < B*(1+d*(v-M))*Q^t := by
  have h0 := sub_pos.mpr hm
  have h1 := sub_pos.mpr hmt
  have h2 := sub_pos.mpr hmT
  have h3 := sub_pos.mpr (hm.trans hmT)
  have h4 : 1+(M-v) ≤ (Q/q)^t := by
    have e : Q/q=1+(M-v)/(t-M) := by field_simp; linarith only [he]
    rw [e]
    have hx : 0 ≤ (M-v)/(t-M) := by positivity
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ (M-v)/(t-M)) t)
    rw [add_le_add_iff_left,← mul_div_assoc,le_div_iff₀ h1]
    linarith only [mul_pos (hv.trans hm) h0]
  rw [div_pow,le_div_iff₀ (by positivity)] at h4
  have hp : 1+(M-v) > 0 := by linarith
  rw [add_mul,one_div,inv_mul_eq_div,← lt_sub_iff_add_lt',div_lt_iff₀ h2] at h
  have h5 : T-v < (T-M)*(1+d*(v-M))*(1+(M-v)) := by
    have h6 := mul_lt_mul_of_pos_right h h0
    linarith only [h6,mul_pos h0 h0]
  have h6 : (t:ℝ) < B*(1+d*(v-M))*(1+(M-v)) := by
    apply lt_of_mul_lt_mul_right _ h3.le
    linarith only [mul_lt_mul_of_pos_left h5 ht,
      congrArg (fun u : ℝ => u*(1+d*(v-M))*(1+(M-v))) hB]
  have h7 := pos_of_mul_pos_left (ht.trans h6) hp.le
  exact (mul_lt_mul_of_pos_right h6 (pow_pos hq _)).trans_le
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 h7.le)

end ColoringSingle

set_option maxHeartbeats 3000000
namespace ColoringSingle

lemma endpoint {t : ℕ} {T M v q o p z a d L B : ℝ}
    (ht : 4 ≤ t) (hT : T < t) (hmt : M < T) (hp : 0 < p) (hv : p ≤ v) (hvt : v < t)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : 0 < o) (he : q*(t-v)=o*(t-p))
    (hqe : q*(t-v)=t-T)
    (hL : 0 ≤ L) (hL' : L ≤ 1-1/p) (hd : 0 ≤ d)
    (h : (d+1/(T-M))*(1+(M-p)) < 1)
    (hz : z ≤ o^t) (hz0 : 0 < z) (hpz : p*o=t*z) (ha : a-z=q-o) (hza : z ≤ a)
    (hB : 2 ≤ B) (hBt : B ≤ t) (hBv : v < M) (heB : B*(T-v)=t*(T-M)) :
    (1+L*z+B*(L*(a-z)))*Real.exp (-(B*Real.log q)) <
      B*((1+d*(v-M))/(v*q))+L := by
  have hv0 := hp.trans_le hv
  have ht0 := hv0.trans hvt
  have hb0 : 0 < B := by linarith
  have hqv := sub_pos.mpr (hmt.trans hT)
  let Q := (t-T)/(t-M)
  have hQ : 0 < Q := div_pos (by linarith) hqv
  have heQ : Q*(t-M)=t-T := div_mul_cancel₀ _ hqv.ne'
  have hqQ : q ≤ Q := by
    apply le_of_mul_le_mul_right _ hqv
    linarith only [heQ,hqe,mul_le_mul_of_nonneg_left hBv.le hq.le]
  have hlog := ColoringFactor.log_segment ht0 hb0 hBt hq hQ hT hqe heQ heB
  have hexp : Real.exp (-(B*Real.log q)) ≤ (Q^t)⁻¹ := by
    rw [← Real.exp_log (pow_pos hQ _),Real.log_pow,← Real.exp_neg,
      Real.exp_le_exp,neg_le_neg_iff]
    exact hlog
  have hpos : 0 < T-M := by linarith
  have hl := transfer ht0 hBv (hmt.trans hT) hmt hv0 hq hQ (heQ.trans hqe.symm) hd
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith : 1+(M-v) ≤ 1+(M-p)) (by positivity)) h) heB
  have hbase := base ht hp hv hvt hq hq1 ho he hL hL' hz hpz ha
  have h0 := mul_le_mul_of_nonneg_right hBt (mul_nonneg hL (sub_nonneg.mpr hza))
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqQ t) hL
  have h2 := mul_lt_mul_of_pos_right hl (show 0 < 1/(v*q) by positivity)
  have haz := sub_nonneg.mpr hza
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp
    (by positivity : 0 ≤ 1+L*z+B*(L*(a-z)))) ?_
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity),
    show (1+d*(v-M))/(v*q)=(1+d*(v-M))*(1/(v*q)) by ring]
  linarith only [hbase,h0,h1,h2]

lemma short {M d L v p T q o a R z : ℝ}
    (hv0 : 0 < v) (hpv : p ≤ v) (hvt : v ≤ T)
    (hd : 0 ≤ d) (hd' : d*M ≤ 1) (hL : 0 ≤ L)
    (ho : 0 < o) (hoq : o ≤ q) (heq : q=1-R+a)
    (h1 : p*(1-L*(1-2*R+z)) < 2*o*(1+d*(p-M)))
    (h2 : T*(1-L*(1-2*R+z)) < 2*o*(1+d*(T-M))) :
    (1+L*z+2*(L*(a-z)))*Real.exp (-(2*Real.log q)) < 2*((1+d*(v-M))/(v*q))+L := by
  have h : v*(1-L*(1-2*R+z)) < 2*o*(1+d*(v-M)) := by
    rcases hpv.eq_or_lt with e|e
    · rwa [← e]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ T-p by linarith)
    linarith only [mul_lt_mul_of_pos_left h2 (sub_pos.mpr e),
      mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hvt)]
  have hq := ho.trans_le hoq
  have hp : 0 ≤ 1+d*(v-M) := by linarith only [hd',mul_nonneg hd hv0.le]
  have h3 := mul_le_mul_of_nonneg_right hoq hp
  have h4 := mul_nonneg (mul_nonneg hv0.le hL) (sq_nonneg (q-1))
  rw [Real.exp_neg,show 2*Real.log q=Real.log (q^2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity),← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  field_simp
  linarith only [h,h3,h4,congrArg (fun w : ℝ => 2*v*L*w) heq]

end ColoringSingle

set_option maxHeartbeats 3500000
namespace ColoringSingle

lemma cost {L H X : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1/2) (hH : 0 ≤ H)
    (hx : 0 ≤ X) (hX : X ≤ 5) :
    (1+L*X)*ColoringHarmonic.phi (X-H) ≤ 1+L*H := by
  rcases le_total X H with h|h
  · rw [ColoringHarmonic.phi,if_pos (by linarith : X-H ≤ 0),mul_one]
    gcongr
  have he : ColoringDense.edge L 5 H (1+L*H) := by
    refine ColoringDense.edge_tangent hL le_rfl hH (h.trans hX) (by positivity)
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num) ?_ ?_
    · norm_num [ColoringTilt.line,ColoringTilt.num,ColoringTilt.slope,ColoringRational.P,
        ColoringRational.Q]
    norm_num [ColoringTilt.line,ColoringTilt.num,ColoringTilt.slope,ColoringRational.P,
      ColoringRational.Q]
    linarith only [mul_le_mul_of_nonneg_right hL' (show 0 ≤ 5-H by linarith),
      mul_nonneg (mul_nonneg hL hH) (show 0 ≤ 5-H by linarith)]
  exact he X hx hX

end ColoringSingle

theorem coloring_profile_factor_single {t c : ℕ} {z M R p T d L : ℝ}
    (ht : 4 ≤ t) (hc : 2 ≤ c) (hz : 0 < z) (hR : R=c*z) (hr : R < 1)
    (hT : T=t*R) (hp : p*(1-R+z)=t*z) (hm : M < T) (hm' : M ≤ 10)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hL : 0 ≤ L) (hL1 : L ≤ 1/2) (hLp : L ≤ 1-1/p)
    (hd : 0 ≤ d) (hd' : d*M ≤ 1)
    (h : (d+1/(T-M))*(1+(M-p)) < 1)
    (h1 : p*(1-L*(1-2*R+z)) < 2*(1-R+z)*(1+d*(p-M)))
    (h2 : T*(1-L*(1-2*R+z)) < 2*(1-R+z)*(1+d*(T-M))) :
    coloring_profile_factor_test t c z M := by
  subst R
  let R := (c:ℝ)*z
  let s := 1-R
  let o := s+z
  have hs : 0 < s := sub_pos.mpr hr
  have ho : 0 < o := add_pos hs hz
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hp0 : 0 < p := pos_of_mul_pos_left (hp.symm ▸ mul_pos ht0 hz : 0 < p*o) ho.le
  have hTt : T < t := hT.trans_lt (mul_lt_of_lt_one_right ht0 hr)
  have hzo : z ≤ o^t := by
    have hz' := hcore 1 (by omega)
    rw [Nat.cast_one,one_mul] at hz'
    rw [show o=1-((c:ℝ)-1)*z by unfold o s R; ring]
    exact hz'
  let r := (1-d*M)/t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) ht0.le
  refine ⟨r,0,d,L,hr0,le_rfl,hL,?_,?_⟩
  · unfold r; rw [div_mul_cancel₀ _ ht0.ne']; linarith
  intro b hb hbt a y X hzy hya hs1 _ _ hmax _ hax hu
  let q := s+a
  have hza := hzy.trans hya
  have ha := hz.trans_le hza
  have hq : 0 < q := add_pos hs ha
  have hq1 : q ≤ 1 := hs1
  have hoq : o ≤ q := add_le_add_right hza s
  let v := (t:ℝ)*(a/q)
  have hv0 : 0 < v := by unfold v; positivity
  have hvq : v*q=t*a := by unfold v; field_simp
  have he : q*(t-v)=t-T := by
    rw [mul_sub,mul_comm q v,hvq,hT]
    unfold q s R
    ring
  have hev : q*(t-v)=o*(t-p) := by
    change p*o=t*z at hp
    linarith only [hvq,hp,congrArg (fun u : ℝ => t*u) (show q-a=o-z by unfold q o; ring)]
  have hvt : v < t := mul_lt_of_lt_one_right ht0 ((div_lt_one hq).mpr
    (by unfold q; linarith))
  have hvT : v ≤ T := by
    linarith only [he,mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hvt.le)]
  have hpv : p ≤ v := by
    apply le_of_mul_le_mul_left _ ho
    linarith only [hev,mul_le_mul_of_nonneg_right hoq (sub_nonneg.mpr hvt.le)]
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hbt' : (b:ℝ) ≤ t := by exact_mod_cast hbt
  let C := (1+d*(v-M))/(v*q)
  have heC : r*a⁻¹+d*q⁻¹=C := by
    unfold r C; field_simp
    linarith only [hvq,congrArg (fun u : ℝ => d*u*v) hvq,congrArg (fun u : ℝ => d*u*M) hvq]
  refine ⟨C,r*(q/a)^2+d,?_,?_⟩
  · intro j hj _
    have hx : 0 < (j:ℝ) := by exact_mod_cast hj
    have aux := mul_le_mul_of_nonneg_left (ColoringFactor.inverse_line hs ha (mul_pos hx hz)) hr0
    rw [← heC]
    change r*a⁻¹+d*q⁻¹+(r*(q/a)^2+d)*((s+j*z)⁻¹-q⁻¹) ≤ r*(j*z)⁻¹+d*(s+j*z)⁻¹
    unfold q
    linarith only [aux]
  have hlow := ColoringSingle.short hv0 hpv hvT hd hd' hL ho hoq (rfl : q=1-R+a) h1 h2
  have haa : a-z=q-o := by unfold q o; ring
  have hD := mul_nonneg hL (sub_nonneg.mpr hza)
  have hG : 0 ≤ 1+L*z := by positivity
  let A := (1+L*z+(b:ℝ)*(L*(a-z)))*Real.exp (-((b:ℝ)*Real.log q))
  have hbound : A ≤ b*C+L ∧ (b<t → A < b*C+L) := by
    rcases lt_or_ge v M with hvm|hvm
    · let B := (t:ℝ)*(T-M)/(T-v)
      have hpos := sub_pos.mpr (hvm.trans hm)
      have heB : B*(T-v)=t*(T-M) := div_mul_cancel₀ _ hpos.ne'
      have hBt : B ≤ t := (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
      have hbB : (b:ℝ) ≤ B := by
        apply (le_div_iff₀ hpos).mpr
        change M ≤ b*(a/q)+((t:ℝ)-b)*(1-(1-R)) at hmax
        change T=t*R at hT
        rw [hT]
        unfold v
        linarith only [mul_le_mul_of_nonneg_left hmax ht0.le]
      have hhigh := ColoringSingle.endpoint ht hTt hm hp0 hpv hvt hq hq1 ho hev he
        hL hLp hd h hzo hz hp haa hza (hb'.trans hbB) hBt hvm heB
      have hh : A < b*C+L := coloring_profile_dense_segment hq hq1 hb' hbB hG hD hlow hhigh
      exact ⟨hh.le,fun _ => hh⟩
    have hi : (1+L*z+(t:ℝ)*(L*(a-z)))*Real.exp (-((t:ℝ)*Real.log q)) ≤ t*C+L := by
      rw [Real.exp_neg,← Real.log_pow,Real.exp_log (by positivity),← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      refine (ColoringSingle.base ht hp0 hpv hvt hq hq1 ho hev hL hLp hzo hp haa).trans ?_
      have hdv : 0 ≤ d*(v-M) := mul_nonneg hd (sub_nonneg.mpr hvm)
      unfold C
      gcongr
      linarith
    rcases hbt.eq_or_lt with e|e
    · subst b; exact ⟨hi,fun e => (lt_irrefl _ e).elim⟩
    have he' : (b:ℝ)<t := by exact_mod_cast e
    have hh : A < b*C+L := ColoringSingle.segment hq hq1 hb' he' hG hD hlow hi
    exact ⟨hh.le,fun _ => hh⟩
  have hq2 : (2:ℝ) ≤ b/q := (le_div_iff₀ hq).mpr (by linarith)
  have hx0 := ha.trans_le hax
  have hx : X ≤ 5 := by
    change X ≤ (M-((b:ℝ)/q-2)*z)/2 at hu
    linarith only [hu,hm',mul_nonneg (sub_nonneg.mpr hq2) hz.le]
  let H := z+(b:ℝ)*(a-z)
  have hH : 0 ≤ H := add_nonneg hz.le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hza))
  have hphi := ColoringPairs.anti (show X-H ≤ X-b*a+((b:ℝ)-1)*y by
    unfold H; linarith only [mul_le_mul_of_nonneg_left hzy (by linarith : 0 ≤ (b:ℝ)-1)])
  have hpr := (mul_le_mul_of_nonneg_left hphi (by positivity : 0 ≤ 1+L*X)).trans
    (ColoringSingle.cost hL hL1 hH hx0.le hx)
  have hfin : (1+L*X)*(ColoringHarmonic.phi (X-b*a+((b:ℝ)-1)*y)/q^b) ≤ A := by
    unfold A
    rw [Real.exp_neg,← Real.log_pow,Real.exp_log (by positivity),← div_eq_mul_inv,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold H at hpr
    linarith only [hpr]
  simp only [zero_mul,zero_div,add_zero]
  exact ⟨hfin.trans hbound.1,fun e => hfin.trans_lt (hbound.2 e)⟩

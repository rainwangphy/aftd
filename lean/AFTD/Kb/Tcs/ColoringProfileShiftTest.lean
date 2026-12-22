import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileDenseSegment
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileDenseConvex
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_shift_test

Topic: information   Node: 3c7edfb1767c

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

Two affine price bounds in b(a−z) imply the factor test above single-core mass tz/(1−cz+z) under short, capacity and growth conditions.
-/

set_option maxHeartbeats 3000000
namespace ColoringShift

lemma square {t : ℕ} {M v q Q : ℝ} (ht : 4 ≤ t)
    (hm : 1 ≤ M) (hv : M ≤ v) (hvt : v < t)
    (hq : 0 < q) (hQ : 0 < Q) (he : q*(t-v)=Q*(t-M)) :
    (1+(v-M)/2)^2 ≤ (q/Q)^(t-1) := by
  have ht1 : 0 < (t:ℝ)-v := by linarith
  have heq : q/Q=1+(v-M)/((t:ℝ)-v) := by field_simp; linarith only [he]
  have hq0 : 0 ≤ (v-M)/((t:ℝ)-v) := div_nonneg (by linarith) ht1.le
  let u := (q/Q)^(((t-1:ℕ):ℝ)/2)
  have hu : 1+((t:ℝ)-1)/2*((v-M)/(t-v)) ≤ u := by
    unfold u
    rw [heq,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
    exact one_add_mul_self_le_rpow_one_add (by linarith) (by
      have : (4:ℝ) ≤ t := by exact_mod_cast ht
      linarith)
  have hu' : u^2 = (q/Q)^(t-1) := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  rw [← hu']
  apply pow_le_pow_left₀ (by linarith) _ 2
  refine le_trans ?_ hu
  rw [add_le_add_iff_left,← mul_div_assoc,le_div_iff₀ ht1]
  linarith only [mul_le_mul_of_nonneg_right (hm.trans hv) (sub_nonneg.mpr hv)]

lemma cubic {d x M F V : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (h0 : M*F < 1)
    (h1 : F+M*V ≤ 1+d) (h2 : V ≤ 1/4+d) :
    (M+x)*(F+V*x) < (1+d*x)*(1+x/2)^2 := by
  linarith only [h0,mul_le_mul_of_nonneg_right h1 hx,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg x),show 0 ≤ d*x^3 by positivity]

end ColoringShift

theorem coloring_profile_shift_rising {t : ℕ} {M v q Q d G S Z L D : ℝ}
    (ht : 4 ≤ t) (hm : 1 ≤ M) (hv : M ≤ v) (hvt : v < t)
    (hq : 0 < q) (hq1 : q ≤ 1) (hQ : 0 < Q) (he : q*(t-v)=Q*(t-M))
    (hd : 0 ≤ d) (hS : 0 ≤ S) (hL : 0 ≤ L) (hD : D=(Q^t)⁻¹)
    (h0 : (G+S*(M*Q-Z))*D < t*(1/(M*Q))+L)
    (h1 : (D*Q/t)*(G+S*(M*Q-Z+M*(t/(t-M)))) ≤ 1+d+L*(Q/t))
    (h2 : (D*Q/t)*S*(t/(t-M)) ≤ 1/4+d) :
    G+S*(v*q-Z) < (t*((1+d*(v-M))/(v*q))+L)*q^t := by
  have hm0 : 0 < M := by linarith
  have hv0 := hm0.trans_le hv
  have ht0 := hv0.trans hvt
  have htm := sub_pos.mpr (hv.trans_lt hvt)
  have hQq : Q ≤ q := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hvt)
    linarith only [he,mul_le_mul_of_nonneg_left hv hQ.le]
  have hd0 : 0 < D := hD.symm ▸ inv_pos.mpr (pow_pos hQ _)
  let x := v-M
  let F := (D*Q/t)*(G+S*(M*Q-Z))-L*(Q/t)
  let V := (D*Q/t)*S*(t/(t-M))
  have hx : 0 ≤ x := sub_nonneg.mpr hv
  have hF : M*F < 1 := by
    unfold F
    field_simp at h0 ⊢
    linarith only [h0]
  have hV : F+M*V ≤ 1+d := by
    unfold F V
    linarith only [h1]
  have hsq := ColoringShift.square ht hm hv hvt hq hQ he
  have hpow := (ColoringShift.cubic hd hx hF hV h2).trans_le
    (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1+d*x))
  have hdiff : v*q-M*Q ≤ t/((t:ℝ)-M)*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ htm]
    unfold x
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1
      (sub_nonneg.mpr hv)) ht0.le,congrArg (fun x => M*x) he]
  have haux : (D*Q/t)*(G+S*(v*q-Z))-L*(Q/t) ≤ F+V*x := by
    have h := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ D*Q/t*S by positivity)
    unfold F V
    linarith only [h]
  rw [show M+x=v by unfold x; ring] at hpow
  have h4 := (mul_le_mul_of_nonneg_left haux hv0.le).trans_lt hpow
  rw [div_pow,hD] at h4
  have hQpow : Q^t=Q^(t-1)*Q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hqpow : q^t=q^(t-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hQpow] at h4
  have h5 : G+S*(v*q-Z) < t*((1+d*(v-M))/(v*q))*q^t+L*Q^t := by
    rw [hqpow,hQpow]
    field_simp at h4 ⊢
    unfold x at h4
    linarith only [h4]
  rw [add_mul]
  exact h5.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hQ.le hQq t) hL) _)

set_option maxHeartbeats 2000000
namespace ColoringShift

def lineTest (t R M z d L g S : ℝ) (Q D : ℝ) : Prop :=
  (0 ≤ g ∧ 0 ≤ S) ∧
  (∀ a : ℝ, z ≤ a → a ≤ R →
    let q := 1-R+a
    0 < 2*(1-M*d)*q^2+t*a*(2*d*q+L*(2*q-1)-g-2*S*(a-z))) ∧
  (∀ v B : ℝ, t*z ≤ v*Q → v ≤ M → 2 ≤ B → B*(t*R-v)=t*(t*R-M) →
    v*((g*D-L)*((1-R)/B)+S*D*(1-R)*(v*Q-t*z)/t) <
      (1+d*(v-M))*(1-v/t)) ∧
  (D*Q/t)*(g+S*(M*Q-t*z+M*(t/(t-M)))) ≤ 1+d+L*(Q/t) ∧
  (D*Q/t)*S*(t/(t-M)) ≤ 1/4+d

lemma short {t z a q v d M L g S : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hq : 0 < q) (hv : 0 < v) (he : v*q=t*a) (hL : 0 ≤ L)
    (h2 : 0 < 2*(1-M*d)*q^2+t*a*(2*d*q+L*(2*q-1)-g-2*S*(a-z))) :
    (g+2*(S*(a-z)))*Real.exp (-(2*Real.log q)) < 2*((1+d*(v-M))/(v*q))+L := by
  rw [Real.exp_neg,show 2*Real.log q = Real.log (q^2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity),← div_eq_mul_inv]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [he]
  field_simp
  linarith only [h2,mul_nonneg (mul_nonneg (mul_nonneg ht.le ha.le) hL) (sq_nonneg (q-1)),
    congrArg (fun u : ℝ => 2*d*q*u) he]

lemma long {t z R M d L g S Q D v B q : ℝ}
    (ht : 0 < t) (hR : R < 1) (hq : 0 < q) (hQ : q ≤ Q)
    (hv : 0 < v) (hm : v ≤ M) (he : q*(t-v) = t-t*R)
    (hB : 2 ≤ B) (heB : B*(t*R-v) = t*(t*R-M))
    (hvz : t*z ≤ v*q)
    (hD : 0 ≤ D) (h : lineTest t R M z d L g S Q D) :
    (g+B*(S*(v*q/t-z)))*D < B*((1+d*(v-M))/(v*q))+L := by
  have hs : 0 < 1-R := by linarith
  have hb : 0 < B := by linarith
  have hp := h.2.2.1 _ _ (hvz.trans (mul_le_mul_of_nonneg_left hQ hv.le)) hm hB heB
  have heq : 1-v/t=(1-R)/q := by field_simp; linarith only [he]
  rw [heq] at hp
  have hsq := h.1.2
  have hlt : v*((g*D-L)*((1-R)/B)+S*D*(1-R)*(v*q-t*z)/t) <
      (1+d*(v-M))*((1-R)/q) := lt_of_le_of_lt (by gcongr) hp
  apply lt_of_mul_lt_mul_left _ hs.le
  field_simp at hlt ⊢
  linarith only [hlt,mul_lt_mul_of_pos_left hlt hs]

lemma adjust {t : ℕ} {z R M d L g S Q D v B q : ℝ}
    (ht : 4 ≤ t) (hR : R < 1) (hm : 1 ≤ M)
    (hd : 0 ≤ d) (hvz : t*z ≤ v*q) (hmz : t*z ≤ M*Q)
    (hq : 0 < q) (hq1 : q ≤ 1) (hv : 0 < v) (hvt : v < t) (he : q*(t-v) = t-t*R)
    (hQ : 0 < Q) (heQ : Q*(t-M) = t-t*R)
    (hL : 0 ≤ L) (hD : D = (Q^t)⁻¹)
    (h : lineTest t R M z d L g S Q D)
    (hB : 2 ≤ B) (hBt : B ≤ t)
    (hb : (v ≤ M ∧ B*(t*R-v)=t*(t*R-M)) ∨ (M ≤ v ∧ B=t)) :
    (g+B*(S*(v*q/t-z)))*Real.exp (-(B*Real.log q)) < B*((1+d*(v-M))/(v*q))+L := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hd0 : 0 ≤ D := hD.symm ▸ inv_nonneg.mpr (pow_nonneg hQ.le _)
  obtain ⟨hg,hS⟩ := h.1
  rcases hb with ⟨hv',hb⟩|⟨hv',rfl⟩
  · have hqQ : q ≤ Q := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hvt)
      linarith only [he,heQ,mul_le_mul_of_nonneg_left hv' hQ.le]
    have hl := ColoringFactor.log_segment ht0 (by linarith) hBt hq hQ
      (mul_lt_of_lt_one_right ht0 hR) he heQ hb
    have hle : Real.exp (-(B*Real.log q)) ≤ D := by
      rw [hD,← Real.exp_log (pow_pos hQ _),Real.log_pow,← Real.exp_neg,
        Real.exp_le_exp,neg_le_neg_iff]
      exact hl
    have haz : 0 ≤ v*q/t-z := sub_nonneg.mpr ((le_div_iff₀ ht0).mpr (by linarith only [hvz]))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (add_nonneg hg (mul_nonneg (by linarith) (by positivity))))
      (long ht0 hR hq hqQ hv hv' he hB hb hvz hd0 h)
  have hm0 : 0 < M := by linarith
  have hx := long ht0 hR hQ le_rfl hm0 le_rfl heQ hB rfl hmz hd0 h
  rw [sub_self,mul_zero,add_zero,
    show (t:ℝ)*(S*(M*Q/t-z))=S*(M*Q-t*z) by field_simp] at hx
  have ha := coloring_profile_shift_rising ht hm hv' hvt hq hq1 hQ (he.trans heQ.symm)
    hd hS hL hD hx h.2.2.2.1 h.2.2.2.2
  rw [show (t:ℝ)*(S*(v*q/t-z))=S*(v*q-t*z) by field_simp,Real.exp_neg,
    ← Real.log_pow,Real.exp_log (by positivity),← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  exact ha
end ColoringShift

set_option maxHeartbeats 3000000
open ColoringDense ColoringShift

theorem coloring_profile_shift_test {t c : ℕ} {z Z M d L U J g S g' S' : ℝ}
    (ht : 4 ≤ t) (hz : 0 < z) (hzZ : z ≤ Z) (hr : c*z < 1)
    (hm : 1 ≤ M) (hm' : M ≤ t*(c*z)) (hp : t*z ≤ M*(1-c*z+z))
    (hd : 0 ≤ d) (hd1 : d*M ≤ 1) (hL : 0 ≤ L)
    (hu : M/2 ≤ U) (hj : Z ≤ J) (hju : J ≤ U)
    (h0 : edge L U Z g) (h1 : edge L U J (g+S*(J-Z)))
    (h2 : edge L U J (g'+S'*(J-Z))) (h3 : 1+L*U ≤ g'+S'*(U-Z))
    (htests :
      let R := (c:ℝ)*z
      let Q := (1-R)*t/(t-M)
      ColoringShift.lineTest t R M z d L g S Q (Q^t)⁻¹ ∧ ColoringShift.lineTest t R M z d L g' S' Q (Q^t)⁻¹) :
    coloring_profile_factor_test t c z M := by
  let R := (c:ℝ)*z
  change R < 1 at hr
  change M ≤ t*R at hm'
  change t*z ≤ M*(1-R+z) at hp
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hm0 : 0 < M := by linarith
  have hs := sub_pos.mpr hr
  have hmt := hm'.trans_lt (mul_lt_of_lt_one_right ht0 hr)
  have htm := sub_pos.mpr hmt
  let Q := (1-R)*t/(t-M)
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have heQ : Q*(t-M) = t-t*R := by unfold Q; rw [div_mul_cancel₀ _ htm.ne']; ring
  have hmz : t*z ≤ M*Q := by
    apply le_of_mul_le_mul_right _ htm
    linarith only [mul_le_mul_of_nonneg_left hp ht0.le,congrArg (fun x : ℝ => M*x) heQ]
  let r := (1-d*M)/t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) ht0.le
  refine ⟨r,0,d,L,hr0, le_rfl,hL,?_,?_⟩
  · unfold r; rw [div_mul_cancel₀ _ ht0.ne']; linarith
  intro b hb hbt a y X hy hya hs1 _ _ hmax _ hax hu'
  let q := 1-R+a
  have hza := hy.trans hya
  have ha := hz.trans_le hza
  rw [sub_sub_cancel] at hmax
  have hq : 0 < q := add_pos hs ha
  have hq1 : q ≤ 1 := hs1
  let v := (t : ℝ)*(a/q)
  have hv : 0 < v := by unfold v; positivity
  have hvq : v*q=t*a := by unfold v; field_simp
  have he : q*(t-v) = t-t*R := by
    rw [mul_sub,mul_comm q v,hvq]; unfold q; ring
  have hvt : v < t := mul_lt_of_lt_one_right ht0 ((div_lt_one hq).mpr
    (by unfold q; linarith))
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbt' : (b : ℝ) ≤ t := by exact_mod_cast hbt
  let C := (1+d*(v-M))/(v*q)
  have heC : r*a⁻¹+d*q⁻¹=C := by unfold r C; field_simp; linarith only [hvq,congrArg (fun u : ℝ => d*u*v) hvq,congrArg (fun u : ℝ => d*u*M) hvq]
  refine ⟨r*a⁻¹+d*q⁻¹,r*(q/a)^2+d,?_,?_⟩
  · intro j hj _
    have hx : 0 < (j:ℝ) := by exact_mod_cast hj
    have aux := mul_le_mul_of_nonneg_left (ColoringFactor.inverse_line hs ha (mul_pos hx hz)) hr0
    change r*a⁻¹+d*q⁻¹+(r*(q/a)^2+d)*((1-R+j*z)⁻¹-q⁻¹) ≤ r*(j*z)⁻¹+d*(1-R+j*z)⁻¹
    unfold q
    linarith only [aux]
  have hvz : t*z ≤ v*q := hvq.symm ▸ mul_le_mul_of_nonneg_left hza ht0.le
  obtain ⟨B,hbB,hBt,hend⟩ : ∃ B : ℝ, b ≤ B ∧ B ≤ t ∧
      ((v ≤ M ∧ B*(t*R-v)=t*(t*R-M)) ∨ (M ≤ v ∧ B=t)) := by
    rcases lt_or_ge v M with hvm|hvm
    · have hpos := sub_pos.mpr (hvm.trans_le hm')
      refine ⟨t*(t*R-M)/(t*R-v), (le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_,
        Or.inl ⟨hvm.le,div_mul_cancel₀ _ hpos.ne'⟩⟩
      · change M ≤ b*(a/q)+((t : ℝ)-b)*R at hmax
        unfold v
        linarith only [mul_le_mul_of_nonneg_left hmax ht0.le]
      exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
    exact ⟨t,hbt',le_rfl,Or.inr ⟨hvm,rfl⟩⟩
  have step (G W : ℝ) (h : ColoringShift.lineTest t R M z d L G W Q (Q^t)⁻¹) :
      (G+W*(b*(a-z)))/q^b < b*C+L := by
    have lo := ColoringShift.short ht0 ha hq hv hvq hL (h.2.1 a hza (by unfold q at hq1; linarith))
    have hi := ColoringShift.adjust ht hr hm hd hvz hmz hq hq1 hv hvt he hQ heQ hL rfl h
      (hb'.trans hbB) hBt hend
    rw [show v*q/t = a by rw [hvq,mul_div_cancel_left₀ _ ht0.ne']] at hi
    have hmid := coloring_profile_dense_segment hq hq1 hb' hbB h.1.1
      (mul_nonneg h.1.2 (sub_nonneg.mpr hza)) lo hi
    rw [Real.exp_neg,← Real.log_pow,Real.exp_log (pow_pos hq _),← div_eq_mul_inv,
      mul_left_comm (b : ℝ) W] at hmid
    exact hmid
  have x0 := ha.trans_le hax
  have hq2 : (2:ℝ) ≤ b/q := (le_div_iff₀ hq).mpr (by linarith)
  have xu : X ≤ U := by
    change X ≤ (M-((b:ℝ)/q-2)*z)/2 at hu'
    linarith only [hu',hu,mul_nonneg (sub_nonneg.mpr hq2) hz.le]
  let H := Z+b*(a-z)
  have hZ := hz.trans_le hzZ
  have hH : Z ≤ H := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hza))
  have main : (1+L*X)*ColoringHarmonic.phi (X-H)/q^b < b*C+L := by
    by_cases hbj : H ≤ J
    · have hedge := edge_between (g:=g-S*Z) (S:=S) hH hbj hZ.le hju hL
        (by rw [sub_add_cancel]; exact h0)
        (by rw [show g-S*Z+S*J=g+S*(J-Z) by ring]; exact h1) coloring_profile_dense_convex
      rw [show g-S*Z+S*H=g+S*(b*(a-z)) by unfold H; ring] at hedge
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hedge X x0.le xu) (by positivity))
        (step _ _ htests.1)
    have heU : edge L U U (g'-S'*Z+S'*U) := by
      intro Y _ hyu
      rw [ColoringHarmonic.phi,if_pos (by linarith : Y-U ≤ 0),mul_one]
      linarith only [h3,mul_le_mul_of_nonneg_left hyu hL]
    have hedge : edge L U H (g'-S'*Z+S'*H) := by
      rcases le_total H U with hy|hy
      · rw [show g'+S'*(J-Z)=g'-S'*Z+S'*J by ring] at h2
        exact edge_between (le_of_not_ge hbj) hy (hZ.le.trans hj) le_rfl hL h2 heU coloring_profile_dense_convex
      intro Y hY hYU
      rw [ColoringHarmonic.phi,if_pos (by linarith : Y-H ≤ 0),mul_one]
      linarith only [h3,mul_le_mul_of_nonneg_left hy htests.2.1.2,
        mul_le_mul_of_nonneg_left hYU hL]
    rw [show g'-S'*Z+S'*H=g'+S'*(b*(a-z)) by unfold H; ring] at hedge
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hedge X x0.le xu) (by positivity))
      (step _ _ htests.2)
  have hphi := ColoringPairs.anti (show X-H ≤ X-b*a+((b:ℝ)-1)*y by
    unfold H; linarith only [hzZ,mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ (b:ℝ)-1)])
  have hall := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hphi (by positivity : 0 ≤ 1+L*X)) (pow_nonneg hq.le b)) main
  simp only [zero_mul,zero_div,add_zero,heC,← mul_div_assoc]
  exact ⟨hall.le,fun _ => hall⟩

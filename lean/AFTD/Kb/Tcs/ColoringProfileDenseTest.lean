import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseConvex
import AFTD.Kb.Tcs.ColoringProfileDenseSegment
import AFTD.Kb.Tcs.ColoringProfileDenseRising
import AFTD.Kb.Tcs.ColoringProfileDiscountTangent
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileDualRadial
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount

/-!
# coloring_profile_dense_test

Topic: information   Node: 57918dcce348

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 23≤t and 4/3≤M≤tR, the continuous factor test follows from two affine price bounds joined at J on [0,U], U≥M/2, with the short and long inequalities of lineTest and the specified row slope.
-/

set_option maxHeartbeats 2000000
namespace ColoringDense

lemma interp {l h x g S : ℝ} {f : ℝ → ℝ}
    (hl : l ≤ x) (hh : x ≤ h)
    (hc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      f (u*l+(1-u)*h) ≤ u*f l+(1-u)*f h)
    (ha : f l ≤ g+S*l) (hb : f h ≤ g+S*h) : f x ≤ g+S*x := by
  rcases hh.eq_or_lt with he|he
  · rwa [he]
  have hpos : 0 < h-l := by linarith
  let u := (h-x)/(h-l)
  have hu : 0 ≤ u := div_nonneg (by linarith) hpos.le
  have hu' : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hv : 0 ≤ 1-u := by linarith
  have eq : u*l+(1-u)*h=x := by unfold u; field_simp; ring
  have hx := hc u hu hu'
  rw [eq] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,
    congrArg (fun z : ℝ => S*z) eq]

def edge (L U h c : ℝ) : Prop :=
  ∀ X : ℝ, 0 ≤ X → X ≤ U → (1+L*X)*ColoringHarmonic.phi (X-h) ≤ c

lemma edge_tangent {L U h c p : ℝ} (hL : 0 ≤ L) (hu : U ≤ 5)
    (hh : 0 ≤ h) (hhU : h ≤ U) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 5)
    (h0 : 1+L*h ≤ c*ColoringTilt.line p 0)
    (h1 : 1+L*U ≤ c*ColoringTilt.line p (U-h)) :
    edge L U h c := by
  intro X hx hxu
  have aux (v : ℝ) (h0v : 0 ≤ v) (hv : v ≤ U-h) :
      (1+L*(h+v))*ColoringHarmonic.phi v ≤ c := by
    have h5 : v ≤ 5 := by linarith
    have he : 1+L*(h+v) ≤ c*ColoringTilt.line p v := by
      rcases h0v.eq_or_lt with e|e
      · simpa [← e] using h0
      have hi := add_pos_of_pos_of_nonneg e (sub_nonneg.mpr hv)
      have hu0 : 0 < U-h := by linarith
      apply le_of_mul_le_mul_left _ hu0
      unfold ColoringTilt.line at *
      linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hv),
        mul_le_mul_of_nonneg_left h1 e.le]
    have hupp := coloring_profile_rational_discount v
    have hpos : 0 ≤ ColoringRational.upper v := (ColoringRadial.phi_nonneg v).trans hupp
    refine (mul_le_mul_of_nonneg_left hupp (by positivity : 0 ≤ 1+L*(h+v))).trans ?_
    refine (mul_le_mul_of_nonneg_right he hpos).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hc (coloring_profile_discount_tangent h0v h5 hp hp')
  rcases le_total h X with hle|hle
  · simpa only [add_sub_cancel] using aux (X-h) (by linarith) (by linarith)
  have hh' := aux 0 le_rfl (by linarith)
  rw [ColoringHarmonic.phi,if_pos (by linarith : X-h ≤ 0),mul_one]
  simp [ColoringHarmonic.phi] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hle hL]

lemma edge_between {l h x L U g S : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (h0 : 0 ≤ l) (hu : h ≤ U) (hL : 0 ≤ L)
    (ha : edge L U l (g+S*l)) (hb : edge L U h (g+S*h))
    (cv : ConvexOn ℝ (Set.Ici 0) ColoringHarmonic.phi) :
    edge L U x (g+S*x) := by
  intro X hx hxu
  have basic (y : ℝ) (hly : l ≤ y) (hyh : y ≤ h) : 1+L*y ≤ g+S*y := by
    apply interp (f:=fun u => 1+L*u) hly hyh
    · intro u _ _
      exact le_of_eq (by ring)
    · simpa [ColoringHarmonic.phi] using ha l h0 (by linarith)
    · simpa [ColoringHarmonic.phi] using hb h (by linarith) hu
  by_cases hxx : X ≤ x
  · rw [ColoringHarmonic.phi,if_pos (by linarith : X-x ≤ 0),mul_one]
    exact le_trans (by gcongr : 1+L*X ≤ 1+L*x) (basic x hl hh)
  have ht : x ≤ min h X := le_min hh (by linarith)
  apply interp (f:=fun a => (1+L*X)*ColoringHarmonic.phi (X-a)) hl ht _ (ha X hx hxu)
  · rcases le_total h X with hle|hle
    · rw [min_eq_left hle]
      exact hb X hx hxu
    rw [min_eq_right hle,sub_self,ColoringHarmonic.phi,if_pos le_rfl,mul_one]
    exact basic X (by linarith) hle
  intro u hu0 hu1
  have he := cv.2 (Set.mem_Ici.mpr (show 0 ≤ X-l by linarith))
    (Set.mem_Ici.mpr (sub_nonneg.mpr (min_le_right h X))) hu0
    (sub_nonneg.mpr hu1) (by ring)
  simp only [smul_eq_mul] at he
  rw [show u*(X-l)+(1-u)*(X-min h X)=X-(u*l+(1-u)*min h X) by ring] at he
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+L*X)]

end ColoringDense

set_option maxHeartbeats 2000000
namespace ColoringDense

def lineTest (t R M d L g S : ℝ) (Q D : ℝ) : Prop :=
  (0 ≤ g ∧ 0 ≤ S) ∧
  (∀ a : ℝ, 0 < a → a ≤ R →
    let q := 1-R+a
    0 < 2*(1-M*d)*q^2+t*a*(2*d*q+L*(2*q-1)-g-2*S*a)) ∧
  (∀ v B : ℝ, 0 < v → v ≤ M → 2 ≤ B → B*(t*R-v)=t*(t*R-M) →
    v*((g*D-L)*((1-R)/B)+S*D*(1-R)*Q*(v/t)) <
      (1+d*(v-M))*(1-v/t))

lemma short {t a q v d M L g S : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hq : 0 < q) (hv : 0 < v) (he : v*q=t*a) (hL : 0 ≤ L)
    (h2 : 0 < 2*(1-M*d)*q^2+t*a*(2*d*q+L*(2*q-1)-g-2*S*a)) :
    (g+2*(S*a))*Real.exp (-(2*Real.log q)) < 2*((1+d*(v-M))/(v*q))+L := by
  rw [Real.exp_neg,show 2*Real.log q = Real.log (q^2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity),← div_eq_mul_inv]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [he]
  field_simp
  linarith only [h2,mul_nonneg (mul_nonneg (mul_nonneg ht.le ha.le) hL) (sq_nonneg (q-1)),
    congrArg (fun u : ℝ => 2*d*q*u) he]

lemma long {t R M d L g S Q D v B q : ℝ}
    (ht : 0 < t) (hR : R < 1) (hq : 0 < q) (hQ : q ≤ Q)
    (hv : 0 < v) (hm : v ≤ M) (he : q*(t-v) = t-t*R)
    (hB : 2 ≤ B) (heB : B*(t*R-v) = t*(t*R-M))
    (hD : 0 ≤ D) (h : lineTest t R M d L g S Q D) :
    (g+B*(S*(v*q/t)))*D < B*((1+d*(v-M))/(v*q))+L := by
  have hs : 0 < 1-R := by linarith
  have hb : 0 < B := by linarith
  have hp := h.2.2 _ _ hv hm hB heB
  have heq : 1-v/t=(1-R)/q := by field_simp; linarith only [he]
  rw [heq] at hp
  have hsq := h.1.2
  have hlt : v*((g*D-L)*((1-R)/B)+S*D*(1-R)*q*(v/t)) <
      (1+d*(v-M))*((1-R)/q) := lt_of_le_of_lt (by gcongr) hp
  apply lt_of_mul_lt_mul_left _ hs.le
  field_simp at hlt ⊢
  linarith only [hlt,mul_lt_mul_of_pos_left hlt hs]

lemma adjust {t : ℕ} {R M d L g S Q D v B q : ℝ}
    (ht : 23 ≤ t) (hR : R < 1) (hm : 4/3 ≤ M)
    (hd : 0 ≤ d) (hd1 : d*M ≤ 1) (hd2 : 2 ≤ (d+23/25)*M)
    (hq : 0 < q) (hv : 0 < v) (hvt : v < t) (he : q*(t-v) = t-t*R)
    (hQ : 0 < Q) (heQ : Q*(t-M) = t-t*R)
    (hL : 0 ≤ L) (hD : D = (Q^t)⁻¹)
    (h : lineTest t R M d L g S Q D)
    (hB : 2 ≤ B) (hBt : B ≤ t)
    (hb : (v ≤ M ∧ B*(t*R-v)=t*(t*R-M)) ∨ (M ≤ v ∧ B=t)) :
    (g+B*(S*(v*q/t)))*Real.exp (-(B*Real.log q)) < B*((1+d*(v-M))/(v*q))+L := by
  have ht' : (23 : ℝ) ≤ t := by exact_mod_cast ht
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
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (add_nonneg hg (mul_nonneg (by linarith) (by positivity))))
      (long ht0 hR hq hqQ hv hv' he hB hb hd0 h)
  have hm0 : 0 < M := by linarith
  have hx := long ht0 hR hQ le_rfl hm0 le_rfl heQ hB rfl hd0 h
  rw [hD,sub_self,mul_zero,add_zero,← div_eq_mul_inv,div_lt_iff₀ (by positivity),
    mul_left_comm (t : ℝ) S,mul_div_cancel₀ _ ht0.ne',mul_comm _ (Q^t)] at hx
  have ha := coloring_profile_dense_rising ht hm hv' hvt hd hd1 hd2 hQ hq (heQ.trans he.symm)
    hL hg hS hx
  rw [mul_left_comm (t : ℝ) S,mul_div_cancel₀ _ ht0.ne', Real.exp_neg,
    ← Real.log_pow,Real.exp_log (by positivity),← div_eq_mul_inv,div_lt_iff₀ (by positivity),
    mul_comm _ (q^t)]
  exact ha
end ColoringDense

set_option maxHeartbeats 3000000
open ColoringDense

theorem coloring_profile_dense_test {t : ℕ} {R M d L U J g S g' S' : ℝ}
    (ht : 23 ≤ t) (hr : R < 1)
    (hm : 4/3 ≤ M) (hm' : M ≤ t*R)
    (hd : 0 ≤ d) (hd1 : d*M ≤ 1) (hd2 : 2 ≤ (d+23/25)*M) (hL : 0 ≤ L)
    (hu : M/2 ≤ U) (hj : 0 ≤ J) (hju : J ≤ U)
    (h0 : edge L U 0 g) (h1 : edge L U J (g+S*J))
    (h2 : edge L U J (g'+S'*J)) (h3 : 1+L*U ≤ g'+S'*U)
    (htests :
      let Q := (1-R)*t/(t-M)
      lineTest t R M d L g S Q (Q^t)⁻¹ ∧ lineTest t R M d L g' S' Q (Q^t)⁻¹) :
    coloring_profile_factor_limit t R M := by
  have ht' : (23 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hm0 : 0 < M := by linarith
  have hs := sub_pos.mpr hr
  have hmt := hm'.trans_lt (mul_lt_of_lt_one_right ht0 hr)
  have htm := sub_pos.mpr hmt
  let Q := (1-R)*t/(t-M)
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have heQ : Q*(t-M) = t-t*R := by unfold Q; rw [div_mul_cancel₀ _ htm.ne']; ring
  let r := (1-d*M)/t
  refine ⟨r,0,d,L,div_nonneg (by linarith) ht0.le, le_rfl,hL,?_,?_⟩
  · unfold r; rw [div_mul_cancel₀ _ ht0.ne']; linarith
  intro b hb hbt a y X hy hya hs1 hmin hmax hax hu'
  let q := 1-R+a
  have ha := hy.trans_le hya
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
  have step (G W : ℝ) (h : lineTest t R M d L G W Q (Q^t)⁻¹) :
      (G+W*(b*a))/q^b < b*C+L := by
    have lo := ColoringDense.short ht0 ha hq hv hvq hL (h.2.1 a ha (by unfold q at hq1; linarith))
    have hi := adjust ht hr hm hd hd1 hd2 hq hv hvt he hQ heQ hL rfl h
      (hb'.trans hbB) hBt hend
    rw [show v*q/t = a by rw [hvq,mul_div_cancel_left₀ _ ht0.ne']] at hi
    have hmid := coloring_profile_dense_segment hq hq1 hb' hbB h.1.1
      (mul_nonneg h.1.2 ha.le) lo hi
    rw [Real.exp_neg,← Real.log_pow,Real.exp_log (pow_pos hq _),← div_eq_mul_inv,
      mul_left_comm (b : ℝ) W] at hmid
    exact hmid
  have x0 := ha.trans_le hax
  have xu := hu'.trans hu
  have main : (1+L*X)*ColoringHarmonic.phi (X-b*a)/q^b < b*C+L := by
    by_cases hbj : (b : ℝ)*a ≤ J
    · have hedge := edge_between (show 0 ≤ (b : ℝ)*a by positivity) hbj le_rfl hju hL
        (by simpa using h0 : edge L U 0 (g+S*0)) h1 coloring_profile_dense_convex
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hedge X x0.le xu) (by positivity))
        (step _ _ htests.1)
    have heU : edge L U U (g'+S'*U) := by
      intro Y _ hyu
      rw [ColoringHarmonic.phi,if_pos (by linarith : Y-U ≤ 0),mul_one]
      exact le_trans (by gcongr : 1+L*Y ≤ 1+L*U) h3
    have hedge : edge L U (b*a) (g'+S'*(b*a)) := by
      rcases le_total (b*a) U with hy|hy
      · exact edge_between (le_of_not_ge hbj) hy hj le_rfl hL h2 heU coloring_profile_dense_convex
      intro Y hY hYU
      rw [ColoringHarmonic.phi,if_pos (by linarith : Y-b*a ≤ 0),mul_one]
      exact le_trans (by gcongr : 1+L*Y ≤ 1+L*U)
        (h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy htests.2.1.2) _))
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hedge X x0.le xu) (by positivity))
      (step _ _ htests.2)
  dsimp only
  change (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/q^b) ≤ b*(r*a⁻¹+d*q⁻¹)+0*(_ : ℝ)+L ∧
    (b<t → (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/q^b) < b*(r*a⁻¹+d*q⁻¹)+0*(_ : ℝ)+L)
  have hyb : 0 ≤ ((b : ℝ)-1)*y := mul_nonneg (by linarith) hy.le
  have hp := ColoringPairs.anti (le_add_of_nonneg_right (a:=X-b*a) hyb)
  have hall := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+L*X)) (pow_nonneg hq.le b)) main
  simp only [zero_mul,zero_div,add_zero,heC,← mul_div_assoc]
  exact ⟨hall.le,fun _ => hall⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileShiftTest
import AFTD.Kb.Tcs.ColoringProfileDenseCheck
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileDiscountTangent
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# coloring_profile_shift_check

Topic: information   Node: 0b769e1f7f5c

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4 and effective mass above tz/(1−cz+z), verified shifted strip coefficients in an admissible zone imply the factor test.
-/

set_option maxHeartbeats 4000000
namespace ColoringShift

structure Zone (t R M Q D x h z V l A B W U K E P Z w b s : ℝ) : Prop where
  ht : 0 < t
  hr : 0 < R
  hr1 : R < 1
  hhi : t*R ≤ h
  hz : 1/t ≤ z
  hm : 1 ≤ M
  hmu : M ≤ U
  huv : U ≤ V
  hv : z*V < 1
  hzh : z*h ≤ 1
  hs : 1-R ≤ s
  he : D*Q/t ≤ E
  hd : 0 < D
  hq : 0 < Q
  hx : 0 < x
  hZ : 0 ≤ Z
  hZx : Z ≤ t*x
  hZq : t*x ≤ M*Q
  hw : Q ≤ w
  hb : b ≤ Q/t
  price : ∀ v j : ℝ, 0 < v → v ≤ M → 2 ≤ j → j*(t*R-v) = t*(t*R-M) →
    ∀ L g f c : ℝ, 0 ≤ L → 0 ≤ g → 0 ≤ f → 0 ≤ c → g*P ≤ K*f+c+L*W →
      (g*D-L)*((1-R)/j) ≤ A*f*(l-v)+B*c

variable {t R M Q D x h z V l A B W U K E P Z w b s d L g S f c : ℝ}

lemma zone_line (Y : Zone t R M Q D x h z V l A B W U K E P Z w b s)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hg : 0 ≤ g) (hS : 0 ≤ S) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hrd : 0 < 1-U*d) (hp : 0 < K*f+c+L*W-g*P)
    (hs : ∀ a : ℝ, Z ≤ a → a ≤ h →
      let q := 1-z*(h-a)
      0 < 2*(1-U*d)*q*q+a*(2*d*q+L*(2*q-1)-g-2*S*z*(a-Z)))
    (hl : ∀ v : ℝ, Z/w ≤ v → v ≤ V →
      0 < (1+d*(v-U))*(1-z*v)-E*S*s*v*(v-Z/w)-v*(A*f*(l-v)+B*c))
    (h1 : E*(g+S*(V*w-Z+V/(1-z*V))) ≤ 1+d+L*b)
    (h2 : E*S/(1-z*V) ≤ 1/4+d) :
    lineTest t R M x d L g S Q D := by
  have ht := Y.ht
  have hm := Y.hm
  have hmu := Y.hmu
  have hmv := hmu.trans Y.huv
  have hz : 0 < z := (one_div_pos.mpr ht).trans_le Y.hz
  have hq := Y.hq
  have hw := hq.trans_le Y.hw
  have hD := Y.hd
  have hx := Y.hx
  have hz0 := Y.hZ
  have hm0 := zero_lt_one.trans_le hm
  have hv0 := hm0.trans_le hmv
  have hE : 0 ≤ E := le_trans (by positivity) Y.he
  have hR := sub_pos.mpr Y.hr1
  have hzt : 1-z*V ≤ 1-M/t := by
    have h := mul_le_mul Y.hz hmv hm0.le hz.le
    rw [one_div,inv_mul_eq_div] at h
    exact sub_le_sub_left h _
  have hzv := sub_pos.mpr Y.hv
  have hzm := hzv.trans_le hzt
  have hscale : t/(t-M) ≤ 1/(1-z*V) := by
    rw [show t/(t-M)=1/(1-M/t) by field_simp]
    exact one_div_le_one_div_of_le hzv hzt
  refine ⟨⟨hg,hS⟩,?_,?_,?_,?_⟩
  · intro a ha har
    have h0 := Y.hZx.trans (mul_le_mul_of_nonneg_left ha ht.le)
    have hhi := (mul_le_mul_of_nonneg_left har ht.le).trans Y.hhi
    have ta0 := hz0.trans h0
    have hh := hs (t*a) h0 hhi
    let q := 1-z*(h-t*a)
    have hq' : q ≤ 1-R+a := by
      have h1 := mul_le_mul Y.hz (sub_le_sub_right Y.hhi (t*a))
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left har ht.le)) hz.le
      rw [show 1/t*(t*R-t*a)=R-a by field_simp] at h1
      unfold q; linarith only [h1]
    have hq0 : 0 ≤ q := by
      unfold q
      linarith only [Y.hzh,mul_nonneg hz.le ta0]
    have h1 : a-x ≤ z*(t*a-Z) := by
      have h := mul_le_mul Y.hz (sub_le_sub_left Y.hZx (t*a))
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ha ht.le)) hz.le
      rwa [show 1/t*(t*a-t*x)=a-x by field_simp] at h
    have hu : 1-U*d ≤ 1-M*d := by gcongr
    have hq2 : 2*(1-U*d)*q*q ≤ 2*(1-M*d)*(1-R+a)^2 := by
      have ha0 := hx.trans_le ha
      have hm0 := hrd.trans_le hu
      rw [sq,← mul_assoc]
      gcongr
    have h3 : 2*d*q+L*(2*q-1)-g-2*S*z*(t*a-Z) ≤
        2*d*(1-R+a)+L*(2*(1-R+a)-1)-g-2*S*(a-x) := by
      linarith only [mul_le_mul_of_nonneg_left hq' hd,
        mul_le_mul_of_nonneg_left hq' hL,mul_le_mul_of_nonneg_left h1 hS]
    exact hh.trans_le (add_le_add hq2 (mul_le_mul_of_nonneg_left h3 ta0))
  · intro v j hvq hvm hj he
    have hv : 0 < v := pos_of_mul_pos_left ((mul_pos ht hx).trans_le hvq) hq.le
    have hvV := hvm.trans hmv
    have hvw : Z/w ≤ v := (div_le_iff₀ hw).mpr
      ((Y.hZx.trans hvq).trans (mul_le_mul_of_nonneg_left Y.hw hv.le))
    have h0 := hl v hvw hvV
    have hzl := mul_le_mul Y.hz hvV hv.le hz.le
    have hzv : 1-z*v ≤ 1-v/t := by
      linarith only [mul_le_mul_of_nonneg_right Y.hz hv.le,show (1/t)*v=v/t by ring]
    have hd' : 0 ≤ 1+d*(v-U) := by linarith only [hrd,mul_nonneg hd hv.le]
    have he' := mul_le_mul
      (show 1+d*(v-U) ≤ 1+d*(v-M) by gcongr) hzv
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hvV hz.le).trans Y.hv.le))
        (show 0 ≤ 1+d*(v-M) by linarith only [hd',mul_le_mul_of_nonneg_left hmu hd])
    have h1 := Y.price v j hv hvm hj he L g f c hL hg hf hc (sub_pos.mp hp).le
    have h2 : S*D*(1-R)*(v*Q-t*x)/t ≤ E*S*s*(v-Z/w) := by
      have hQx : Z/w ≤ t*x/Q := div_le_div₀ (by positivity) Y.hZx hq Y.hw
      have hk : 0 ≤ v-t*x/Q := sub_nonneg.mpr ((div_le_iff₀ hq).mpr hvq)
      rw [show S*D*(1-R)*(v*Q-t*x)/t=(D*Q/t)*S*(1-R)*(v-t*x/Q) by field_simp]
      have hs' := Y.hs
      have hs0 := hR.trans_le hs'
      have he' := Y.he
      gcongr
    linarith only [h0,he',mul_le_mul_of_nonneg_left h1 hv.le,
      mul_le_mul_of_nonneg_left h2 hv.le]
  · have h3 : M*(t/(t-M)) ≤ V/(1-z*V) := by
      rw [div_eq_mul_one_div V]
      exact mul_le_mul hmv hscale (by
        rw [show t/(t-M)=1/(1-M/t) by field_simp]; positivity) hv0.le
    have h4 := sub_le_sub (mul_le_mul hmv Y.hw hq.le hv0.le) Y.hZx
    have hpos := sub_nonneg.mpr Y.hZq
    have hpos' : 0 ≤ M*(t/(t-M)) := by
      rw [show t/(t-M)=1/(1-M/t) by field_simp]; positivity
    refine le_trans ?_ (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left Y.hb hL) _))
    exact mul_le_mul Y.he (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add h4 h3) hS) _) (by positivity) hE
  rw [div_eq_mul_one_div (E*S)] at h2
  exact (mul_le_mul (mul_le_mul_of_nonneg_right Y.he hS) hscale (by
    rw [show t/(t-M)=1/(1-M/t) by field_simp]; positivity) (by positivity)).trans h2

end ColoringShift

set_option maxHeartbeats 4500000
namespace ColoringShift
open ColoringDense

lemma span {a b x : ℝ} (hl : a ≤ x) (hh : x ≤ b) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ a+(b-a)*y=x := by
  rcases hl.eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [h]⟩
  have hp : 0 < b-a := by linarith
  exact ⟨(x-a)/(b-a),div_nonneg (by linarith) hp.le,(div_le_one hp).mpr (by linarith),
    by rw [mul_div_cancel₀ _ hp.ne']; ring⟩

def smallPoly (h z Z : ℚ) (U d L g S : Pair) (x y : ℚ) : ℚ :=
  let a := Z+(h-Z)*y
  let q := 1-z*(h-a)
  2*(1-join U x*join d x)*q*q+a*(2*join d x*q+join L x*(2*q-1)-join g x-2*join S x*z*(a-Z))

def large (z V A B l s R : ℚ) (U E d S f c : Pair) (x y : ℚ) : ℚ :=
  let v := R+(V-R)*y
  (1+join d x*(v-join U x))*(1-z*v)-join E x*join S x*s*v*(v-R)-v*(A*join f x*(l-v)+B*join c x)

lemma cover_short {h z Z : ℚ} {U d L g S : Pair}
    (hc : ok (smallPoly h z Z U d L g S)) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (a : ℝ) (ha : (Z:ℝ) ≤ a) (ha' : a ≤ h) :
    let q := 1-z*(h-a)
    0 < 2*(1-mix U x*mix d x)*q*q+a*(2*mix d x*q+mix L x*(2*q-1)-mix g x-2*mix S x*z*(a-Z)) := by
  obtain ⟨y,hy,hy',he⟩ := span ha ha'
  rw [← he]
  refine ok_apply (g:=fun x y =>
    let a := (Z:ℝ)+(h-Z:ℝ)*y
    let q := 1-z*(h-a)
    2*(1-mix U x*mix d x)*q*q+a*(2*mix d x*q+mix L x*(2*q-1)-mix g x-2*mix S x*z*(a-Z)))
    hc ?_ ?_ hx hx' hy hy'
  · intro u v; simp [smallPoly,cast_join]
  constructor
  · intro y x
    simp only [mix]
    ring
  intro x y
  dsimp only
  ring

lemma cover_large {z V A B l s R : ℚ} {U E d S f c : Pair}
    (hc : ok (large z V A B l s R U E d S f c)) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (v : ℝ) (hv : (R:ℝ) ≤ v) (hv' : v ≤ V) :
    0 < (1+mix d x*(v-mix U x))*(1-z*v)-mix E x*mix S x*s*v*(v-R)-v*(A*mix f x*(l-v)+B*mix c x) := by
  obtain ⟨y,hy,hy',he⟩ := span hv hv'
  rw [← he]
  refine ok_apply (g:=fun x y =>
    let v := (R:ℝ)+(V-R:ℝ)*y
    (1+mix d x*(v-mix U x))*(1-z*v)-mix E x*mix S x*s*v*(v-R)-v*(A*mix f x*(l-v)+B*mix c x))
    hc ?_ ?_ hx hx' hy hy'
  · intro u v; simp [large,cast_join]
  constructor
  · intro y x
    simp only [mix]
    ring
  intro x y
  dsimp only
  ring

end ColoringShift

set_option maxHeartbeats 3400000
namespace ColoringShift
open ColoringDense
def endpoint (p H I : ℚ) (U L g S : Pair) : Prop :=
  0 ≤ p ∧ p ≤ 5 ∧
  pos (fun x => (join g x+join S x*(H-I))*tangent p 0-1-join L x*H) ∧
  pos (fun x => (join g x+join S x*(H-I))*tangent p (join U x/2-H)-1-join L x*(join U x/2))
instance (p H I : ℚ) (U L g S : Pair) : Decidable (endpoint p H I U L g S) := by
  unfold endpoint; infer_instance

lemma edge_of_endpoint {p H I : ℚ} {U L g S : Pair}
    (hc : endpoint p H I U L g S) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hL : 0 ≤ mix L x) (hg : 0 ≤ mix g x) (hS : 0 ≤ mix S x)
    (hi : (I:ℝ) ≤ H) (hh : 0 ≤ (H:ℝ)) (hhu : (H:ℝ) ≤ mix U x/2) (hu : mix U x/2 ≤ 5) :
    edge (mix L x) (mix U x/2) H (mix g x+mix S x*(H-I)) := by
  obtain ⟨ha,hb,hl,hr⟩ := hc
  have : 0 ≤ (H:ℝ)-I := sub_nonneg.mpr hi
  apply edge_tangent (p:=(p:ℝ)) hL hu hh hhu (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hb)
  · have hp := pos_apply (g:=fun x =>
        (mix g x+mix S x*(H-I))*ColoringTilt.line p 0-1-mix L x*H)
        hl (by intro u; simp [cast_join,cast_tangent])
          (by intro x; simp only [mix]; ring) hx hx'
    linarith only [hp]
  have hp := pos_apply (g:=fun x =>
      (mix g x+mix S x*(H-I))*ColoringTilt.line p (mix U x/2-H)-1-mix L x*(mix U x/2))
      hr (by intro u; simp [cast_join,cast_tangent])
        (by intro x; simp only [mix,ColoringTilt.line]; ring) hx hx'
  linarith only [hp]

def pay (h z V l A B W Z w b s : ℚ) (U K E P d L g S f c : Pair) : Prop :=
  good g ∧ good S ∧ good f ∧ good c ∧
  pos (fun x => join K x*join f x+join c x+join L x*W-join g x*join P x) ∧
  ok (smallPoly h z Z U d L g S) ∧ ok (large z V A B l s (Z/w) U E d S f c) ∧
  pos (fun x => 1+join d x+join L x*b-join E x*(join g x+join S x*(V*w-Z+V/(1-z*V)))) ∧
  pos (fun x => 1/4+join d x-join E x*join S x/(1-z*V))

instance (h z V l A B W Z w b s : ℚ) (U K E P d L g S f c : Pair) :
    Decidable (pay h z V l A B W Z w b s U K E P d L g S f c) := by unfold pay; infer_instance

lemma apply_pay {h z V l A B W Z w b s : ℚ} {U K E P d L g S f c : Pair}
    {t R M Q D x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (Y : ColoringShift.Zone t R M Q D y h z V l A B W (mix U x) (mix K x) (mix E x) (mix P x) Z w b s)
    (hd : 0 ≤ mix d x) (hL : 0 ≤ mix L x) (hc : 0 < 1-mix U x*mix d x)
    (a : pay h z V l A B W Z w b s U K E P d L g S f c) :
    ColoringShift.lineTest t R M y (mix d x) (mix L x) (mix g x) (mix S x) Q D := by
  obtain ⟨hg,hS,hf,hm,hp,hs,hl,h1,h2⟩ := a
  refine ColoringShift.zone_line Y hd hL (mix_nonneg hg hx hx') (mix_nonneg hS hx hx')
    (mix_nonneg hf hx hx') (mix_nonneg hm hx hx') ?_
    (pos_apply (g:=fun x => mix K x*mix f x+mix c x+mix L x*W-mix g x*mix P x)
      hp (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx')
    (cover_short hs hx hx') ?_ ?_ ?_
  · exact hc
  · intro v hv hv'
    simpa only [Rat.cast_div] using cover_large hl hx hx' v (by rw [Rat.cast_div]; exact hv) hv'
  · have hh := pos_apply (g:=fun x => 1+mix d x+mix L x*b-
        mix E x*(mix g x+mix S x*((V:ℝ)*w-Z+V/(1-(z:ℝ)*V))))
      h1 (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
    exact (sub_pos.mp hh).le
  have hh := pos_apply (g:=fun x => 1/4+mix d x-mix E x*mix S x/(1-(z:ℝ)*V))
    h2 (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  exact (sub_pos.mp hh).le


end ColoringShift

set_option maxHeartbeats 3000000
namespace ColoringShift
open ColoringDense

def check (h z V l A B W Z q b s I J : ℚ) (U K E P : Pair) (w : Ticket) : Prop :=
  0 ≤ I ∧ I ≤ J ∧ J ≤ U.a/2 ∧ J ≤ U.b/2 ∧ U.a/2 ≤ 5 ∧ U.b/2 ≤ 5 ∧
  good w.d ∧ good w.L ∧
  pos (fun x => 1-join U x*join w.d x) ∧
  endpoint w.p I I U w.L w.g w.S ∧
  endpoint w.q J I U w.L w.g w.S ∧
  endpoint w.q J I U w.L w.G w.H ∧
  pos (fun x => join w.G x+join w.H x*(join U x/2-I)-1-join w.L x*(join U x/2)) ∧
  pay h z V l A B W Z q b s U K E P w.d w.L w.g w.S w.f w.c ∧
  pay h z V l A B W Z q b s U K E P w.d w.L w.G w.H w.j w.k

instance (h z V l A B W Z q b s I J : ℚ) (U K E P : Pair) (w : Ticket) :
    Decidable (check h z V l A B W Z q b s I J U K E P w) := by unfold check; infer_instance

end ColoringShift
open ColoringDense

theorem coloring_profile_shift_check {h z V l A B W Z q b s I J : ℚ} {U K E P : Pair} {w : Ticket}
    {t c : ℕ} {y M x : ℝ} (ht : 4 ≤ t) (hM : M ≤ t*(c*y))
    (hy : y ≤ (I:ℝ)) (hp : t*y ≤ M*(1-c*y+y)) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (Y : let R := (c:ℝ)*y
         let Q := (1-R)*t/(t-M)
         ColoringShift.Zone t R M Q (Q^t)⁻¹ y h z V l A B W
           (mix U x) (mix K x) (mix E x) (mix P x) Z q b s)
    (a : ColoringShift.check h z V l A B W Z q b s I J U K E P w) :
    coloring_profile_factor_test t c y M := by
  dsimp only at Y
  obtain ⟨hI,hJ,hja,hjb,hua,hub,hd,hL,hc,h0,h1,h2,h3,hg,hG⟩ := a
  have hd0 := mix_nonneg hd hx hx'
  have hL0 := mix_nonneg hL hx hx'
  have hrd := pos_apply (g:=fun x => 1-mix U x*mix w.d x) hc
    (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  have hlimit := pos_apply (g:=fun x =>
      mix w.G x+mix w.H x*(mix U x/2-I)-1-mix w.L x*(mix U x/2)) h3
    (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  have hI' : 0 ≤ (I:ℝ) := by exact_mod_cast hI
  have hJ' : (I:ℝ) ≤ J := by exact_mod_cast hJ
  have hju : (J:ℝ) ≤ mix U x/2 := by
    have ha : (J:ℝ) ≤ U.a/2 := by exact_mod_cast hja
    have hb : (J:ℝ) ≤ U.b/2 := by exact_mod_cast hjb
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hb hx]
  have hu : mix U x/2 ≤ 5 := by
    have ha : (U.a:ℝ)/2 ≤ 5 := by exact_mod_cast hua
    have hb : (U.b:ℝ)/2 ≤ 5 := by exact_mod_cast hub
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hb hx]
  have h0' := ColoringShift.edge_of_endpoint h0 hx hx' hL0 (mix_nonneg hg.1 hx hx')
    (mix_nonneg hg.2.1 hx hx') le_rfl hI' (hJ'.trans hju) hu
  have h1' := ColoringShift.edge_of_endpoint h1 hx hx' hL0 (mix_nonneg hg.1 hx hx')
    (mix_nonneg hg.2.1 hx hx') hJ' (hI'.trans hJ') hju hu
  have h2' := ColoringShift.edge_of_endpoint h2 hx hx' hL0 (mix_nonneg hG.1 hx hx')
    (mix_nonneg hG.2.1 hx hx') hJ' (hI'.trans hJ') hju hu
  refine coloring_profile_shift_test ht Y.hx hy Y.hr1 Y.hm hM hp hd0 ?_ hL0
    (div_le_div_of_nonneg_right Y.hmu (by norm_num)) hJ' hju
    (by simpa using h0') h1' h2' (by linarith only [hlimit]) ?_
  · linarith only [hrd,mul_le_mul_of_nonneg_left Y.hmu hd0]
  exact ⟨ColoringShift.apply_pay hx hx' Y hd0 hL0 hrd hg,ColoringShift.apply_pay hx hx' Y hd0 hL0 hrd hG⟩

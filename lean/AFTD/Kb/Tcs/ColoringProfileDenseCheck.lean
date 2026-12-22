import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileDiscountTangent
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# coloring_profile_dense_check

Topic: information   Node: ea45bd11ea44

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

A rational ticket satisfying the strip tests at a suitable Zone proves the continuous factor test for any interpolation point in [0,1].
-/

set_option maxHeartbeats 2200000
namespace ColoringDense

def two (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = f 0*(1-x)^2+(4*f (1/2)-f 0-f 1)*(1-x)*x+f 1*x^2

def pass {K : Type} [CommRing K] [LT K] (a b c : K) : Prop :=
  0 < a ∧ 0 < c ∧ (0 < 4*b-a-c ∨ (4*b-a-c)^2 < 4*a*c)

instance {K : Type} [CommRing K] [LT K] [DecidableLT K] (a b c : K) :
    Decidable (pass a b c) := by unfold pass; infer_instance

lemma positive_of_three {a b c x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (h : pass a b c) : 0 < a*(1-x)^2+(4*b-a-c)*(1-x)*x+c*x^2 := by
  obtain ⟨ha,hc,hac⟩ := h
  rcases hx.eq_or_lt with rfl|hx
  · simpa using ha
  rcases hac with h|h
  · have hu := sub_nonneg.mpr hy
    positivity
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*a by positivity)
  linarith only [sq_nonneg (2*a*(1-x)+(4*b-a-c)*x),mul_lt_mul_of_pos_right h (sq_pos_of_pos hx)]

def strip (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, two (fun x => f x y)) ∧ ∀ x, two (f x)

lemma verify {f : ℝ → ℝ → ℝ} (hf : strip f)
    (p0 : pass (f 0 0) (f 0 (1/2)) (f 0 1))
    (p1 : pass (f 1 0) (f 1 (1/2)) (f 1 1))
    (pm : let g := fun y => 4*f (1/2) y-f 0 y-f 1 y
          pass (g 0) (g (1/2)) (g 1))
    {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 < f x y := by
  have hp0 := positive_of_three hy hy' p0
  have hp1 := positive_of_three hy hy' p1
  have hp := positive_of_three hy hy' pm
  rw [← hf.2 0 y] at hp0
  rw [← hf.2 1 y] at hp1
  have hmid : 0 < 4*f (1/2) y-f 0 y-f 1 y := by
    linarith only [hp,hf.2 (1/2) y,hf.2 0 y,hf.2 1 y]
  rcases hx.eq_or_lt with rfl|hx
  · exact hp0
  have ht := sub_nonneg.mpr hx'
  have he := hf.1 y x
  dsimp only at he
  rw [he]
  positivity

end ColoringDense

set_option maxHeartbeats 2600000
namespace ColoringDense
structure Zone (t R M Q D h r z V l A B W U K E P : ℝ) : Prop where
  ht : 0 < t
  hr : 0 < R
  hhi : t*R ≤ h
  hrr : R ≤ r
  hr1 : r < 1
  hz : 1/t ≤ z
  hm : 4/3 ≤ M
  hmu : M ≤ U
  huv : U ≤ V
  hv : z*V ≤ 1
  hju : 2*r ≤ U/2
  hu : U/2 ≤ 5
  hmd : M = U ∨ 11/5 ≤ M
  he : D*(1-R)*Q/t ≤ E
  price : ∀ v b : ℝ, 0 < v → v ≤ M → 2 ≤ b → b*(t*R-v) = t*(t*R-M) →
    ∀ L g f c : ℝ, 0 ≤ L → 0 ≤ g → 0 ≤ f → 0 ≤ c → g*P ≤ K*f+c+L*W →
      (g*D-L)*((1-R)/b) ≤ A*f*(l-v)+B*c

variable {t R M Q D h r z V l A B W U K E P d L g S f c : ℝ}

lemma zone_line (Z : Zone t R M Q D h r z V l A B W U K E P)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hg : 0 ≤ g) (hS : 0 ≤ S) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hrd : 0 < 1-U*d) (hp : 0 < K*f+c+L*W-g*P)
    (hs : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      let q := 1-r+r*y
      0 < 2*(1-U*d)*q*q+h*y*(2*d*q+L*(2*q-1)-g-S*(2*r)*y))
    (hl : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      let v := V*y
      0 < (1+d*(v-U))*(1-z*v)-E*S*v*v-v*(A*f*(l-v)+B*c)) :
    lineTest t R M d L g S Q D := by
  have ht := Z.ht
  have hr := Z.hr
  have hm := Z.hm
  have hmu := Z.hmu
  have hr' := Z.hrr
  have hrr := Z.hr1
  have hr0 : 0 < r := by linarith
  refine ⟨⟨hg,hS⟩,?_,?_⟩
  · intro a ha har
    let y := a/R
    have hy : 0 < y := div_pos ha hr
    have hy1 : y ≤ 1 := (div_le_one hr).mpr har
    have ae : R*y=a := mul_div_cancel₀ a hr.ne'
    let q := 1-r+r*y
    let q' := 1-R+a
    have hq : 0 < q := add_pos (by linarith) (by positivity)
    have hq' : q ≤ q' := by
      unfold q q'
      linarith only [ae,mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hy1)]
    have hu : 1-U*d ≤ 1-M*d := by gcongr
    have h0 := hs _ hy.le hy1
    let H := 2*d*q+L*(2*q-1)-g-S*(2*r)*y
    let H' := 2*d*q'+L*(2*q'-1)-g-2*S*a
    have hh : H ≤ H' := by
      have ha' : a ≤ r*y := ae ▸ mul_le_mul_of_nonneg_right hr' hy.le
      unfold H H'
      linarith only [mul_le_mul_of_nonneg_left hq' hd,
        mul_le_mul_of_nonneg_left hq' hL,mul_le_mul_of_nonneg_left ha' hS]
    have hq2 : 2*(1-U*d)*q*q ≤ 2*(1-M*d)*q'^2 := by
      have hq0 := hq.trans_le hq'
      have hm0 := hrd.trans_le hu
      rw [sq,← mul_assoc]
      gcongr
    have htt : t*a ≤ h*y := by
      linarith only [congrArg (fun x => t*x) ae,mul_le_mul_of_nonneg_right Z.hhi hy.le]
    change 0 < 2*(1-U*d)*q*q+h*y*H at h0
    change 0 < 2*(1-M*d)*q'^2+t*a*H'
    rcases le_total H 0 with hp'|hp'
    · linarith only [h0,hq2,mul_le_mul_of_nonpos_right htt hp',
        mul_le_mul_of_nonneg_left hh (mul_pos ht ha).le]
    exact add_pos_of_pos_of_nonneg
      ((show 0 < 2*(1-U*d)*q*q by positivity).trans_le hq2)
      (mul_nonneg (by positivity) (hp'.trans hh))
  intro v b hv hvm hb he
  have hvV := hvm.trans (hmu.trans Z.huv)
  have hV := hv.trans_le hvV
  have h0 := hl (v/V) (by positivity) ((div_le_one hV).mpr hvV)
  dsimp only at h0
  rw [mul_div_cancel₀ _ hV.ne'] at h0
  have hz : 0 < z := (one_div_pos.mpr ht).trans_le Z.hz
  have hzv : z*v ≤ 1 := (mul_le_mul_of_nonneg_left hvV hz.le).trans Z.hv
  have hz' : 1-z*v ≤ 1-v/t := by
    linarith only [mul_le_mul_of_nonneg_right Z.hz hv.le,show (1/t)*v=v/t by ring]
  have hd' : 0 ≤ 1+d*(v-U) := by linarith only [hrd,mul_nonneg hd hv.le]
  have he' := mul_le_mul
    (show 1+d*(v-U) ≤ 1+d*(v-M) by gcongr) hz' (sub_nonneg.mpr hzv)
    (show 0 ≤ 1+d*(v-M) by linarith only [hd',mul_le_mul_of_nonneg_left hmu hd])
  have h1 := Z.price v b hv hvm hb he L g f c hL hg hf hc (sub_pos.mp hp).le
  have h2 : S*D*(1-R)*Q*(v/t) ≤ E*S*v := by
    rw [show S*D*(1-R)*Q*(v/t) = (D*(1-R)*Q/t)*S*v by ring]
    gcongr
    exact Z.he
  linarith only [h0,he',mul_le_mul_of_nonneg_left h1 hv.le,
    mul_le_mul_of_nonneg_left h2 hv.le]
end ColoringDense

set_option maxHeartbeats 2000000
namespace ColoringDense
structure Pair where
  a : ℚ
  b : ℚ

def join (u : Pair) (x : ℚ) : ℚ := (1-x)*u.a+x*u.b
noncomputable def mix (u : Pair) (x : ℝ) : ℝ := (1-x)*u.a+x*u.b
def good (u : Pair) : Prop := 0 ≤ u.a ∧ 0 ≤ u.b
instance (u : Pair) : Decidable (good u) := by unfold good; infer_instance

lemma mix_nonneg {u : Pair} {x : ℝ} (hu : good u) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ mix u x := by
  have h1 := sub_nonneg.mpr hy
  obtain ⟨ha,hb⟩ := hu
  unfold mix
  positivity

lemma cast_join (u : Pair) (x : ℚ) : (join u x : ℝ) = mix u (x:ℝ) := by
  simp [join,mix]

def ok (f : ℚ → ℚ → ℚ) : Prop :=
  pass (f 0 0) (f 0 (1/2)) (f 0 1) ∧ pass (f 1 0) (f 1 (1/2)) (f 1 1) ∧
    (let g := fun y => 4*f (1/2) y-f 0 y-f 1 y
     pass (g 0) (g (1/2)) (g 1))
instance (f : ℚ → ℚ → ℚ) : Decidable (ok f) := by unfold ok; infer_instance

lemma ok_apply {f : ℚ → ℚ → ℚ} {g : ℝ → ℝ → ℝ}
    (h : ok f) (cast : ∀ u v : ℚ, (f u v : ℝ) = g u v)
    (hg : strip g) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 < g x y := by
  have hv (u v w : ℚ) (h1 : pass u v w) : pass (u:ℝ) (v:ℝ) (w:ℝ) := by
    unfold pass at *
    exact_mod_cast h1
  obtain ⟨a,b,c⟩ := h
  have A := hv _ _ _ a
  have B := hv _ _ _ b
  have C := hv _ _ _ c
  push_cast at A B C
  simp only [cast,Rat.cast_zero,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] at A B C
  exact verify hg A B C hx hx' hy hy'

def shortTest (h r : ℚ) (U d L g S : Pair) (x y : ℚ) : ℚ :=
  let q := 1-r+r*y
  2*(1-join U x*join d x)*q*q+h*y*(2*join d x*q+join L x*(2*q-1)-join g x-join S x*(2*r)*y)
def longTest (z V A B l : ℚ) (U E d S f c : Pair) (x y : ℚ) : ℚ :=
  let v := V*y
  (1+join d x*(v-join U x))*(1-z*v)-join E x*join S x*v*v-v*(A*join f x*(l-v)+B*join c x)

lemma short_of_ok {h r : ℚ} {U d L g S : Pair}
    (hc : ok (shortTest h r U d L g S)) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let q := 1-(r:ℝ)+r*y
    0 < 2*(1-mix U x*mix d x)*q*q+h*y*(2*mix d x*q+mix L x*(2*q-1)-mix g x-mix S x*(2*r)*y) := by
  refine ok_apply (g:=fun x y =>
    let q := 1-(r:ℝ)+r*y
    2*(1-mix U x*mix d x)*q*q+h*y*(2*mix d x*q+mix L x*(2*q-1)-mix g x-mix S x*(2*r)*y))
    hc ?_ ?_ hx hx' hy hy'
  · intro u v
    simp [shortTest,cast_join]
  constructor
  · intro y x
    simp only [mix]
    ring
  intro x y
  dsimp only
  ring

lemma long_of_ok {z V A B l : ℚ} {U E d S f c : Pair}
    (hc : ok (longTest z V A B l U E d S f c)) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let v := V*y
    0 < (1+mix d x*(v-mix U x))*(1-z*v)-mix E x*mix S x*v*v-v*(A*mix f x*(l-v)+B*mix c x) := by
  refine ok_apply (g:=fun x y =>
    let v := V*y
    (1+mix d x*(v-mix U x))*(1-z*v)-mix E x*mix S x*v*v-v*(A*mix f x*(l-v)+B*mix c x))
    hc ?_ ?_ hx hx' hy hy'
  · intro u v
    simp [longTest,cast_join]
  constructor
  · intro y x
    simp only [mix]
    ring
  intro x y
  dsimp only
  ring
end ColoringDense

set_option maxHeartbeats 2400000
namespace ColoringDense

def pos (f : ℚ → ℚ) : Prop :=
  0 < f 0 ∧ 0 < f 1 ∧ 0 < 4*f (1/2)-f 0-f 1
instance (f : ℚ → ℚ) : Decidable (pos f) := by unfold pos; infer_instance

lemma pos_apply {f : ℚ → ℚ} {g : ℝ → ℝ}
    (h : pos f) (cast : ∀ u : ℚ, (f u : ℝ) = g u) (hg : two g)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < g x := by
  obtain ⟨a,b,c⟩ := h
  have a' := (Rat.cast_pos.mpr a : 0 < (f 0 : ℝ))
  have b' := (Rat.cast_pos.mpr b : 0 < (f 1 : ℝ))
  have c' := (Rat.cast_pos.mpr c : 0 < ((4*f (1/2)-f 0-f 1 : ℚ) : ℝ))
  simp only [Rat.cast_sub,Rat.cast_mul,cast,Rat.cast_zero,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] at a' b' c'
  exact (hg x).symm ▸ positive_of_three hx hx' (show pass (g 0) (g (1/2)) (g 1) from ⟨a',b',Or.inl c'⟩)

def num (p : ℚ) := 30240+840*p^2+2*p^4
def poly (p : ℚ) := 30240+15120*p+3360*p^2+420*p^3+30*p^4+p^5
def diff (p : ℚ) := 15120+6720*p+1260*p^2+120*p^3+5*p^4
def slope (p : ℚ) := (diff p*num p-poly p*(1680*p+8*p^3))/(num p)^2
def tangent (p x : ℚ) := poly p/num p+slope p*(x-p)
lemma cast_tangent (p x : ℚ) : (tangent p x : ℝ) = ColoringTilt.line p x := by
  simp [tangent,slope,num,poly,diff,ColoringTilt.line,ColoringTilt.slope,
    ColoringTilt.num,ColoringRational.P,ColoringRational.Q]

def endpoint (p H : ℚ) (U L g S : Pair) : Prop :=
  0 ≤ p ∧ p ≤ 5 ∧
  pos (fun x => (join g x+join S x*H)*tangent p 0-1-join L x*H) ∧
  pos (fun x => (join g x+join S x*H)*tangent p (join U x/2-H)-1-join L x*(join U x/2))
instance (p H : ℚ) (U L g S : Pair) : Decidable (endpoint p H U L g S) := by
  unfold endpoint; infer_instance

lemma edge_of_endpoint {p H : ℚ} {U L g S : Pair}
    (hc : endpoint p H U L g S) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hL : 0 ≤ mix L x) (hg : 0 ≤ mix g x) (hS : 0 ≤ mix S x)
    (hh : 0 ≤ (H:ℝ)) (hhu : (H:ℝ) ≤ mix U x/2) (hu : mix U x/2 ≤ 5) :
    edge (mix L x) (mix U x/2) H (mix g x+mix S x*H) := by
  obtain ⟨ha,hb,hl,hr⟩ := hc
  apply edge_tangent (p:=(p:ℝ)) hL hu hh hhu (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hb)
  · have hp := pos_apply (g:=fun x =>
        (mix g x+mix S x*H)*ColoringTilt.line p 0-1-mix L x*H)
        hl (by intro u; simp [cast_join,cast_tangent])
          (by intro x; simp only [mix]; ring) hx hx'
    linarith only [hp]
  have hp := pos_apply (g:=fun x =>
      (mix g x+mix S x*H)*ColoringTilt.line p (mix U x/2-H)-1-mix L x*(mix U x/2))
      hr (by intro u; simp [cast_join,cast_tangent])
        (by intro x; simp only [mix,ColoringTilt.line]; ring) hx hx'
  linarith only [hp]

def pay (h r z V l A B W : ℚ) (U K E P d L g S f c : Pair) : Prop :=
  good g ∧ good S ∧ good f ∧ good c ∧
  pos (fun x => join K x*join f x+join c x+join L x*W-join g x*join P x) ∧
  ok (shortTest h r U d L g S) ∧ ok (longTest z V A B l U E d S f c)

instance (h r z V l A B W : ℚ) (U K E P d L g S f c : Pair) :
    Decidable (pay h r z V l A B W U K E P d L g S f c) := by unfold pay; infer_instance

lemma apply_pay {h r z V l A B W : ℚ} {U K E P d L g S f c : Pair}
    {t R M Q D x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (Z : Zone t R M Q D h r z V l A B W (mix U x) (mix K x) (mix E x) (mix P x))
    (hd : 0 ≤ mix d x) (hL : 0 ≤ mix L x) (hc : 0 < 1-mix U x*mix d x)
    (a : pay h r z V l A B W U K E P d L g S f c) :
    lineTest t R M (mix d x) (mix L x) (mix g x) (mix S x) Q D := by
  obtain ⟨hg,hS,hf,hm,hp,hs,hl⟩ := a
  refine zone_line Z hd hL (mix_nonneg hg hx hx') (mix_nonneg hS hx hx')
    (mix_nonneg hf hx hx') (mix_nonneg hm hx hx') ?_
    (pos_apply (g:=fun x => mix K x*mix f x+mix c x+mix L x*W-mix g x*mix P x)
      hp (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx')
    (fun _ => short_of_ok hs hx hx') (fun _ => long_of_ok hl hx hx')
  exact hc

end ColoringDense

set_option maxHeartbeats 2400000
namespace ColoringDense

structure Ticket where
  d : Pair
  L : Pair
  g : Pair
  S : Pair
  f : Pair
  c : Pair
  G : Pair
  H : Pair
  j : Pair
  k : Pair
  p : ℚ
  q : ℚ

def check (h r z V l A B W : ℚ) (U K E P : Pair) (w : Ticket) : Prop :=
  good w.d ∧ good w.L ∧
  pos (fun x => 1-join U x*join w.d x) ∧
  pos (fun x => join U x*join w.d x+join U x*23/25-2) ∧
  endpoint w.p 0 U w.L w.g w.S ∧
  endpoint w.q (2*r) U w.L w.g w.S ∧
  endpoint w.q (2*r) U w.L w.G w.H ∧
  pos (fun x => join w.G x+join w.H x*(join U x/2)-1-join w.L x*(join U x/2)) ∧
  pay h r z V l A B W U K E P w.d w.L w.g w.S w.f w.c ∧
  pay h r z V l A B W U K E P w.d w.L w.G w.H w.j w.k

instance (h r z V l A B W : ℚ) (U K E P : Pair) (w : Ticket) :
    Decidable (check h r z V l A B W U K E P w) := by unfold check; infer_instance

end ColoringDense
open ColoringDense

theorem coloring_profile_dense_check {h r z V l A B W : ℚ} {U K E P : Pair} {w : Ticket}
    {t : ℕ} {R M x : ℝ} (ht : 23 ≤ t) (hM : M ≤ t*R) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (Z : let Q := (1-R)*t/(t-M)
         Zone t R M Q (Q^t)⁻¹ h r z V l A B W (mix U x) (mix K x) (mix E x) (mix P x))
    (a : check h r z V l A B W U K E P w) : coloring_profile_factor_limit t R M := by
  dsimp only at Z
  obtain ⟨hd,hL,hc,hrise,h0,h1,h2,h3,hg,hG⟩ := a
  have hd0 := mix_nonneg hd hx hx'
  have hL0 := mix_nonneg hL hx hx'
  have hrd := pos_apply (g:=fun x => 1-mix U x*mix w.d x) hc
    (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  have hh := pos_apply (g:=fun x => mix U x*mix w.d x+mix U x*23/25-2) hrise
    (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  have hlimit := pos_apply (g:=fun x =>
      mix w.G x+mix w.H x*(mix U x/2)-1-mix w.L x*(mix U x/2)) h3
    (by intro u; simp [cast_join]) (by intro x; simp only [mix]; ring) hx hx'
  have hr := Z.hr.trans_le Z.hrr
  have hju := Z.hju
  have hu := Z.hu
  have h0' := edge_of_endpoint h0 hx hx' hL0 (mix_nonneg hg.1 hx hx')
    (mix_nonneg hg.2.1 hx hx') (by simp) (by push_cast; linarith) hu
  have h1' := edge_of_endpoint h1 hx hx' hL0 (mix_nonneg hg.1 hx hx')
    (mix_nonneg hg.2.1 hx hx') (by push_cast; linarith) (by push_cast; exact hju) hu
  have h2' := edge_of_endpoint h2 hx hx' hL0 (mix_nonneg hG.1 hx hx')
    (mix_nonneg hG.2.1 hx hx') (by push_cast; linarith) (by push_cast; exact hju) hu
  push_cast at h0' h1' h2'
  refine coloring_profile_dense_test ht (Z.hrr.trans_lt Z.hr1) Z.hm hM hd0 ?_ ?_ hL0
    (div_le_div_of_nonneg_right Z.hmu (by norm_num)) (by positivity) hju
    (by simpa using h0') h1' h2' (by linarith only [hlimit]) ?_
  · linarith only [hrd,mul_le_mul_of_nonneg_left Z.hmu hd0]
  · rcases Z.hmd with he|he
    · rw [he]
      linarith only [hh]
    linarith only [he,mul_nonneg hd0 (show 0 ≤ M by linarith)]
  exact ⟨apply_pay hx hx' Z hd0 hL0 hrd hg,apply_pay hx hx' Z hd0 hL0 hrd hG⟩

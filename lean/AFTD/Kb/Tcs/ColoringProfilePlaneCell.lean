import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseCheck
import AFTD.Kb.Tcs.ColoringProfileDenseConvex
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileDiscountTangent
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_plane_cell

Topic: information   Node: 7c280d2adcf6

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

A checked cell of two supporting planes per support size implies the continuous factor test on its mass interval for 4≤t.
-/

set_option maxHeartbeats 2000000
theorem coloring_profile_plane_tangent {b : ℕ} {Q q Y y : ℝ} (hb : 2 ≤ b)
    (hQ : 0 < Q) (hq : 0 < q) (hY : 0 < Y) (hy : 0 < y) :
    Q^b/Y * (1 + b*((q-Q)/Q) - (y-Y)/Y) ≤ q^b/y := by
  let u := q/Q
  let v := y/Y
  have hu : 0 < u := div_pos hq hQ
  have hv : 0 < v := div_pos hy hY
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  let w := u^((b:ℝ)/2)
  have hw : 1+(b:ℝ)/2*(u-1) ≤ w := by
    have h := one_add_mul_self_le_rpow_one_add (s:=u-1) (p:=(b:ℝ)/2)
      (by linarith) (by linarith)
    rwa [show 1+(u-1)=u by ring] at h
  have hw2 : w^2 = u^b := by
    unfold w
    rw [← Real.rpow_mul_natCast hu.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  have h : v*(1+b*(u-1)-(v-1)) ≤ u^b := by
    rw [← hw2]
    linarith only [mul_le_mul_of_nonneg_left hw hv.le,sq_nonneg (v-w)]
  rw [show (q-Q)/Q=u-1 by unfold u; field_simp,
      show (y-Y)/Y=v-1 by unfold v; field_simp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h
    (show 0 ≤ Q^b/y by positivity)).trans (le_of_eq ?_))
  · unfold v; field_simp
  · unfold u; rw [div_pow]; field_simp

set_option maxHeartbeats 3000000
namespace ColoringPlane

def base {K : Type} [Field K] [LinearOrder K] (b : ℕ) (s r d w L l h A Y D : K) : K :=
  let Q := s+A
  let E := b*r*(Q^b/A)
  let V := b*d*(Q^b/Q)
  let P := w*(b*((b:K)-1))*(Q^b/Y)
  let G := E+V+P+L*Q^b
  let B := G*b/Q-E/A-V/Q
  let C := -(P/Y)
  let W := B-b*D+min (C+((b:K)-1)*D) 0
  G-B*A-C*Y+min (W*l) (W*h)

lemma corners {a y l h : ℝ} (ha : l ≤ a) (ha' : a ≤ h)
    (hy : 0 ≤ y) (hy' : y ≤ a) (B C : ℝ) :
    min ((B+min C 0)*l) ((B+min C 0)*h) ≤ B*a+C*y := by
  have hm : min C 0*a ≤ C*y := by
    rcases le_total C 0 with e|e
    · rw [min_eq_left e]
      exact mul_le_mul_of_nonpos_left hy' e
    rw [min_eq_right e,zero_mul]
    exact mul_nonneg e hy
  refine le_trans (b:=(B+min C 0)*a) ?_ (by rw [add_mul]; gcongr)
  rcases le_total (B+min C 0) 0 with k|k
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left ha' k)
  exact min_le_of_left_le (mul_le_mul_of_nonneg_left ha k)

end ColoringPlane

theorem coloring_profile_plane_lower {b : ℕ} {s r d w L l h A Y D a y : ℝ}
    (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 ≤ r) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hL : 0 ≤ L) (hA : 0 < A) (hY : 0 < Y)
    (hal : l ≤ a) (hah : a ≤ h) (hy : 0 < y) (hya : y ≤ a) :
    ColoringPlane.base b s r d w L l h A Y D + D*(b*a-((b:ℝ)-1)*y) ≤
      (b*(r*a⁻¹+d*(s+a)⁻¹)+w*(b*((b:ℝ)-1)/y)+L)*(s+a)^b := by
  let Q := s+A
  let q := s+a
  have ha := hy.trans_le hya
  have hQ : 0 < Q := add_pos hs hA
  have hq : 0 < q := add_pos hs ha
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hm : 0 ≤ (b:ℝ)-1 := by linarith
  let E := b*r*(Q^b/A)
  let V := b*d*(Q^b/Q)
  let P := w*(b*((b:ℝ)-1))*(Q^b/Y)
  let G := E+V+P+L*Q^b
  let B := G*b/Q-E/A-V/Q
  let C := -(P/Y)
  have leq : ColoringPlane.base b s r d w L l h A Y D + D*(b*a-((b:ℝ)-1)*y) ≤
      G+B*(a-A)+C*(y-Y) := by
    have aux := ColoringPlane.corners hal hah hy.le hya (B-b*D) (C+((b:ℝ)-1)*D)
    let W := B-b*D+min (C+((b:ℝ)-1)*D) 0
    change G-B*A-C*Y+min (W*l) (W*h)+_ ≤ _
    unfold W
    linarith only [aux]
  have h1 := mul_le_mul_of_nonneg_left (coloring_profile_plane_tangent hb hQ hq hA ha)
    (by positivity : 0 ≤ (b:ℝ)*r)
  have h2 := mul_le_mul_of_nonneg_left (coloring_profile_plane_tangent hb hQ hq hQ hq)
    (by positivity : 0 ≤ (b:ℝ)*d)
  have h3 := mul_le_mul_of_nonneg_left (coloring_profile_plane_tangent hb hQ hq hY hy)
    (by positivity : 0 ≤ w*(b*((b:ℝ)-1)))
  have h4 := mul_le_mul_of_nonneg_left (coloring_profile_plane_tangent hb hQ hq
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num)) hL
  have h := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
  rw [show q-Q=a-A by unfold q Q; ring] at h
  refine leq.trans ((le_of_eq ?_).trans (h.trans (le_of_eq ?_)))
  · unfold C B G E V P
    ring
  change _ = (b*(r*a⁻¹+d*q⁻¹)+w*(b*((b:ℝ)-1)/y)+L)*q^b
  ring

set_option maxHeartbeats 2400000
namespace ColoringPlane

def first {K : Type} [Field K] [LinearOrder K] (t b : ℕ) (R lo : K) : K :=
  let v := max 0 ((lo-((t:K)-b)*R)/b)
  (1-R)*v/(1-v)

def last {K : Type} [Field K] [LinearOrder K] (b : ℕ) (R hi : K) : K :=
  let v := min R (hi/b)
  (1-R)*v/(1-v)

lemma limits {t b : ℕ} {R lo hi M a : ℝ}
    (hb : 2 ≤ b) (hr : R < 1) (ha : 0 < a) (hsa : 1-R+a ≤ 1)
    (hlo : lo ≤ M) (hhi : M ≤ hi) (hl : b*(a/(1-R+a)) ≤ M)
    (hu : M ≤ b*(a/(1-R+a))+((t:ℝ)-b)*R) :
    first t b R lo ≤ a ∧ a ≤ last b R hi := by
  let q := 1-R+a
  let v := max 0 ((lo-((t:ℝ)-b)*R)/b)
  let V := min R (hi/b)
  have hs := sub_pos.mpr hr
  have hq : 0 < q := add_pos hs ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : a/q ≤ R := by
    change q ≤ 1 at hsa
    have h := div_le_div_of_nonneg_left hs.le hq hsa
    rw [div_one] at h
    have eq : a/q+(1-R)/q=1 := by unfold q; field_simp; ring
    linarith
  have hm : v ≤ a/q := max_le (by positivity) ((div_le_iff₀ hb').mpr (by
    change M ≤ b*(a/q)+_ at hu
    linarith only [hu,hlo]))
  have hn : a/q ≤ V := le_min he ((le_div_iff₀ hb').mpr (by
    change (b:ℝ)*(a/q) ≤ M at hl
    linarith only [hl,hhi]))
  have hv : v < 1 := hm.trans_lt (he.trans_lt hr)
  have hV : V < 1 := lt_of_le_of_lt (min_le_left _ _) hr
  change (1-R)*v/(1-v) ≤ a ∧ a ≤ (1-R)*V/(1-V)
  rw [div_le_iff₀ (sub_pos.mpr hv),le_div_iff₀ (sub_pos.mpr hV)]
  rw [le_div_iff₀ hq] at hm
  rw [div_le_iff₀ hq] at hn
  unfold q at hm hn
  constructor <;> linarith

def ax (n : ℕ) : ℚ := ((n % 100000000000 : ℕ):ℚ)/100000000000
def py (n : ℕ) : ℚ := ax (n/100000000000)
def slope (n : ℕ) : ℚ := ((n / 10000000000000000000000 : ℕ):ℚ)/100000000000

def pays (b : ℕ) (s r d w L l h u v g f : ℚ) (n : ℕ) : Prop :=
  let A := ax n
  let Y := py n
  let D := slope n
  let I := base b s r d w L l h A Y D
  0 < A ∧ 0 < Y ∧ 0 ≤ D ∧ g < I+D*u ∧ f < I+D*v
instance (b : ℕ) (s r d w L l h u v g f : ℚ) (n : ℕ) :
    Decidable (pays b s r d w L l h u v g f n) := by unfold pays; infer_instance

lemma cast_base (b : ℕ) (s r d w L l h A Y D : ℚ) :
    ((base b s r d w L l h A Y D : ℚ):ℝ) =
      base b (s:ℝ) r d w L l h A Y D := by simp [base]

lemma pay {b n : ℕ} {s r d w L l h u v g f : ℚ} {a y X : ℝ}
    (hb : 2 ≤ b) (hs : 0 < (s:ℝ)) (hr : 0 ≤ (r:ℝ)) (hd : 0 ≤ (d:ℝ))
    (hw : 0 ≤ (w:ℝ)) (hL : 0 ≤ (L:ℝ)) (hal : (l:ℝ) ≤ a) (hah : a ≤ h)
    (hy : 0 < y) (hya : y ≤ a) (hp : pays b s r d w L l h u v g f n)
    (hu : (u:ℝ) ≤ X) (hv : X ≤ v) (hu0 : 0 ≤ (u:ℝ))
    (U : ℝ) (hvU : (v:ℝ) ≤ U)
    (hg : ColoringDense.edge L U u g) (hf : ColoringDense.edge L U v f) :
    let H := b*a-((b:ℝ)-1)*y
    X ≤ H → ∀ Z : ℝ, 0 ≤ Z → Z ≤ U →
      (1+(L:ℝ)*Z)*ColoringHarmonic.phi (Z-X) <
        (b*((r:ℝ)*a⁻¹+(d:ℝ)*((s:ℝ)+a)⁻¹)+(w:ℝ)*(b*((b:ℝ)-1)/y)+L)*((s:ℝ)+a)^b := by
  obtain ⟨hA,hY,hD,hg',hf'⟩ := hp
  let D : ℝ := slope n
  let I := base b (s:ℝ) r d w L l h (ax n) (py n) D
  have hD' : 0 ≤ D := by unfold D; exact_mod_cast hD
  have hgi : (g:ℝ) < I+D*u := by
    have h1 := (Rat.cast_lt (K:=ℝ)).mpr hg'
    simp only [Rat.cast_add,Rat.cast_mul,cast_base] at h1
    exact h1
  have hfi : (f:ℝ) < I+D*v := by
    have h1 := (Rat.cast_lt (K:=ℝ)).mpr hf'
    simp only [Rat.cast_add,Rat.cast_mul,cast_base] at h1
    exact h1
  intro H hx Z hz hz'
  let G := max ((g:ℝ)-D*u) ((f:ℝ)-D*v)
  have hGI : G < I := max_lt (by linarith) (by linarith)
  have h0 : ColoringDense.edge L U u (G+D*u) := fun x hx hx' =>
    (hg x hx hx').trans (sub_le_iff_le_add.mp (le_max_left _ _))
  have h1 : ColoringDense.edge L U v (G+D*v) := fun x hx hx' =>
    (hf x hx hx').trans (sub_le_iff_le_add.mp (le_max_right _ _))
  have h2 := ColoringDense.edge_between hu hv hu0 hvU hL h0 h1
    coloring_profile_dense_convex Z hz hz'
  have h3 : G+D*X < I+D*H := add_lt_add_of_lt_of_le hGI (mul_le_mul_of_nonneg_left hx hD')
  exact (lt_of_le_of_lt h2 h3).trans_le (coloring_profile_plane_lower
    (A:=(ax n:ℝ)) (Y:=(py n:ℝ)) (D:=D) hb hs hr hd hw hL
      (by exact_mod_cast hA) (by exact_mod_cast hY) hal hah hy hya)
end ColoringPlane

set_option maxHeartbeats 2000000
namespace ColoringPlane

structure Row where
  hi : ℚ
  J : ℚ
  d : ℚ
  w : ℚ
  L : ℚ
  g : ℚ
  p : ℚ
  f : ℚ
  q : ℚ
  planes : List (ℕ × ℕ)

def price (t : ℕ) (z : Row) := (1-z.d*z.hi-z.w*(t*((t:ℚ)-1)))/t

def support (t b : ℕ) (R lo : ℚ) (z : Row) (p : ℕ × ℕ) : Prop :=
  let l := first t b R lo
  let h := last b R z.hi
  let check := pays b (1-R) (price t z) z.d z.w z.L l h
  check 0 z.J z.g z.f p.1 ∧ check z.J (z.hi/2) z.f (1+z.L*(z.hi/2)) p.2
instance (t b : ℕ) (R lo : ℚ) (z : Row) (p : ℕ × ℕ) :
    Decidable (support t b R lo z p) := by unfold support; infer_instance

def each (t : ℕ) (R lo : ℚ) (z : Row) (b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (t < b)
  | p::ps => decide (support t b R lo z p) && each t R lo z (b+1) ps

lemma member {t b : ℕ} {R lo : ℚ} {z : Row} {i : ℕ} {ps : List (ℕ × ℕ)}
    (h : each t R lo z i ps = true) (h1 : i ≤ b) (h2 : b ≤ t) :
    ∃ p, support t b R lo z p := by
  induction ps generalizing i with
  | nil => simp [each] at h; omega
  | cons p ps ih =>
    rw [each,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h1.eq_or_lt with e|e
    · subst i; exact ⟨p,h.1⟩
    exact ih h.2 e

def knot (L U H g p : ℚ) : Prop :=
  0 ≤ g ∧ 0 ≤ p ∧ p ≤ 5 ∧
  1+L*H ≤ g*ColoringDense.tangent p 0 ∧ 1+L*U ≤ g*ColoringDense.tangent p (U-H)
instance (L U H g p : ℚ) : Decidable (knot L U H g p) := by unfold knot; infer_instance

lemma knot_edge {L U H g p : ℚ} (h : knot L U H g p)
    (hL : 0 ≤ (L:ℝ)) (hu : (U:ℝ) ≤ 5) (hh : 0 ≤ (H:ℝ)) (hh' : (H:ℝ) ≤ U) :
    ColoringDense.edge L U H g := by
  obtain ⟨ha,hb,hc,h0,h1⟩ := h
  refine ColoringDense.edge_tangent (p:=(p:ℝ)) hL hu hh hh'
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) ?_ ?_
  · simpa [ColoringDense.cast_tangent] using (Rat.cast_le (K:=ℝ)).mpr h0
  simpa [ColoringDense.cast_tangent] using (Rat.cast_le (K:=ℝ)).mpr h1

def cell (t : ℕ) (R lo : ℚ) (z : Row) : Prop :=
  0 ≤ price t z ∧ 0 ≤ z.d ∧ 0 ≤ z.w ∧ 0 ≤ z.L ∧
  0 ≤ z.J ∧ z.J ≤ z.hi/2 ∧ z.hi/2 ≤ 5 ∧
  knot z.L (z.hi/2) 0 z.g z.p ∧ knot z.L (z.hi/2) z.J z.f z.q ∧
  each t R lo z 2 z.planes = true
instance (t : ℕ) (R lo : ℚ) (z : Row) : Decidable (cell t R lo z) := by
  unfold cell; infer_instance

end ColoringPlane
open ColoringPlane

theorem coloring_profile_plane_cell {t : ℕ} {R lo : ℚ} {z : ColoringPlane.Row} {M : ℝ}
    (ht : 4 ≤ t) (hr : R < 1) (hc : ColoringPlane.cell t R lo z)
    (hm : (lo:ℝ) ≤ M) (hm' : M ≤ z.hi) :
    coloring_profile_factor_limit t R M := by
  obtain ⟨hr0,hd,hw,hL,hj,hju,hu,hk,hk',he⟩ := hc
  let U := z.hi/2
  let s := 1-R
  let r := price t z
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hR : (R:ℝ) < 1 := by exact_mod_cast hr
  have hs : 0 < (s:ℝ) := by unfold s; push_cast; linarith
  have hrr : 0 ≤ (r:ℝ) := by exact_mod_cast hr0
  have hd' : 0 ≤ (z.d:ℝ) := by exact_mod_cast hd
  have hw' : 0 ≤ (z.w:ℝ) := by exact_mod_cast hw
  have hL' : 0 ≤ (z.L:ℝ) := by exact_mod_cast hL
  have hJ : 0 ≤ (z.J:ℝ) := by exact_mod_cast hj
  have hJU : (z.J:ℝ) ≤ U := (Rat.cast_le (K:=ℝ)).mpr hju
  have hU : (U:ℝ) ≤ 5 := by unfold U; exact_mod_cast hu
  have h0 := knot_edge hk hL' hU (by simp) (by rw [Rat.cast_zero]; exact hJ.trans hJU)
  have h1 := knot_edge hk' hL' hU hJ hJU
  have h2 : ColoringDense.edge z.L U U ((1+z.L*U:ℚ):ℝ) := by
    intro x _ hx
    rw [ColoringHarmonic.phi,if_pos (sub_nonpos.mpr hx),mul_one]
    push_cast
    gcongr
  refine ⟨r,z.w,z.d,z.L,hrr,hw',hL',?_,?_⟩
  · unfold r price
    push_cast
    rw [div_mul_cancel₀ _ ht0.ne']
    linarith only [mul_le_mul_of_nonneg_left hm' hd']
  intro b hb hbt a y X hy hya hsa hl hh hax hxu
  have ha := hy.trans_le hya
  have hx0 := (ha.trans_le hax).le
  have hxu' : X ≤ (U:ℝ) := by unfold U; push_cast; linarith
  obtain ⟨n,hp,hp'⟩ := ColoringPlane.member he hb hbt
  obtain ⟨ll,uu⟩ := ColoringPlane.limits hb hR ha hsa hm hm' hl hh
  have hal : ((ColoringPlane.first t b R lo : ℚ):ℝ) ≤ a := by
    simpa [ColoringPlane.first] using ll
  have hah : a ≤ ((ColoringPlane.last b R z.hi : ℚ):ℝ) := by
    simpa [ColoringPlane.last] using uu
  let H := b*a-((b:ℝ)-1)*y
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hH : 0 ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hya (by linarith : (0:ℝ) ≤ b),hy]
  let Z := min H (U:ℝ)
  have hz : Z ≤ H := min_le_left _ _
  have hzU : Z ≤ U := min_le_right _ _
  have hz0 : ((0:ℚ):ℝ) ≤ Z := by rw [Rat.cast_zero]; exact le_min hH (hJ.trans hJU)
  let C := b*((r:ℝ)*a⁻¹+(z.d:ℝ)*((s:ℝ)+a)⁻¹)+(z.w:ℝ)*(b*((b:ℝ)-1)/y)+z.L
  have main : (1+(z.L:ℝ)*X)*ColoringHarmonic.phi (X-Z) < C*((s:ℝ)+a)^b := by
    rcases le_total Z (z.J:ℝ) with ha'|ha'
    · exact ColoringPlane.pay hb hs hrr hd' hw' hL' hal hah hy hya hp hz0 ha'
        (by simp) U hJU h0 h1 hz X hx0 hxu'
    exact ColoringPlane.pay hb hs hrr hd' hw' hL' hal hah hy hya hp' ha' hzU
      hJ U le_rfl h1 h2 hz X hx0 hxu'
  have heq : ColoringHarmonic.phi (X-Z) =
      ColoringHarmonic.phi (X-b*a+((b:ℝ)-1)*y) := by
    rw [show X-b*a+((b:ℝ)-1)*y=X-H by unfold H; ring]
    rcases le_total H (U:ℝ) with h|h
    · rw [show Z=H from min_eq_left h]
    rw [show Z=(U:ℝ) from min_eq_right h,ColoringHarmonic.phi,ColoringHarmonic.phi,
      if_pos (sub_nonpos.mpr hxu'),if_pos (sub_nonpos.mpr (hxu'.trans h))]
  rw [heq] at main
  have goal := (div_lt_iff₀ (pow_pos (add_pos hs ha) b)).mpr main
  rw [mul_div_assoc] at goal
  unfold C s at goal
  push_cast at goal
  exact ⟨goal.le,fun _ => goal⟩

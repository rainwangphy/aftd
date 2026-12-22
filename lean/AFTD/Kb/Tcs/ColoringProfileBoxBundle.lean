import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfilePlaneBundle
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfilePlaneCell
import AFTD.Kb.Tcs.ColoringProfileDenseTest
import AFTD.Kb.Tcs.ColoringProfileDenseConvex
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_box_bundle

Topic: information   Node: 3752f920c31c

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

With a tight integer core, a rational bracket for the radius and a verified chain of supporting plane bounds starting at lo imply the factor test for every mass in (lo,tcz].
-/

set_option maxHeartbeats 3000000
namespace ColoringBox

def base {K : Type} [Field K] [LinearOrder K] (b : ℕ) (s r d w L l h A Y D e f : K) (box : Bool) : K :=
  let Q := s+A
  let E := b*r*(Q^b/A)
  let V := b*d*(Q^b/Q)
  let P := w*(b*((b:K)-1))*(Q^b/Y)
  let G := E+V+P+L*Q^b
  let B := G*b/Q-E/A-V/Q
  let C := -(P/Y)
  let Z := C+((b:K)-1)*D
  let W := B-b*D
  G-B*A-C*Y+if box then min (W*l) (W*h) + min (Z*e) (Z*f)
    else min ((W+min Z 0)*l) ((W+min Z 0)*h)+max Z 0*e

lemma line {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (B : ℝ) :
    min (B*l) (B*h) ≤ B*x := by
  rcases le_total B 0 with k|k
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hh k)
  exact min_le_of_left_le (mul_le_mul_of_nonneg_left hl k)

lemma corners {a y l h e f : ℝ} {box : Bool} (ha : l ≤ a) (ha' : a ≤ h)
    (he : e ≤ y) (hy' : y ≤ a) (hf : box=true → y ≤ f) (W Z : ℝ) :
    (if box then min (W*l) (W*h) + min (Z*e) (Z*f)
     else min ((W+min Z 0)*l) ((W+min Z 0)*h)+max Z 0*e) ≤ W*a+Z*y := by
  split
  next h => exact add_le_add (line ha ha' W) (line he (hf h) Z)
  have hm : min Z 0*a+max Z 0*e ≤ Z*y := by
    rcases le_total Z 0 with k|k
    · rw [min_eq_left k,max_eq_right k,zero_mul,add_zero]
      exact mul_le_mul_of_nonpos_left hy' k
    rw [min_eq_right k,max_eq_left k,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left he k
  linarith only [line ha ha' (W+min Z 0),hm]

end ColoringBox

theorem coloring_profile_box_lower {b : ℕ} {s r d w L l h A Y D a y e f : ℝ} {box : Bool}
    (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 ≤ r) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hL : 0 ≤ L) (hA : 0 < A) (hY : 0 < Y)
    (hal : l ≤ a) (hah : a ≤ h) (hy : 0 < y) (hya : y ≤ a) (he : e ≤ y) (hf : box=true → y ≤ f) :
    ColoringBox.base b s r d w L l h A Y D e f box + D*(b*a-((b:ℝ)-1)*y) ≤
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
  have leq : ColoringBox.base b s r d w L l h A Y D e f box + D*(b*a-((b:ℝ)-1)*y) ≤
      G+B*(a-A)+C*(y-Y) := by
    have aux := ColoringBox.corners hal hah he hya hf (B-b*D) (C+((b:ℝ)-1)*D)
    let Z := C+((b:ℝ)-1)*D
    let W := B-b*D
    change G-B*A-C*Y+(if box then min (W*l) (W*h) + min (Z*e) (Z*f)
      else min ((W+min Z 0)*l) ((W+min Z 0)*h)+max Z 0*e)+_ ≤ _
    exact (add_le_add_left (add_le_add_right aux _) _).trans (le_of_eq (by ring))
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

set_option maxHeartbeats 2000000
namespace ColoringBox
open ColoringPlane
def pays (b : ℕ) (s r d w L l h u v g f e F : ℚ) (box : Bool) (n : ℕ) : Prop :=
  let A := ax n
  let Y := py n
  let D := ColoringPlane.slope n
  let I := base b s r d w L l h A Y D e F box
  0 < A ∧ 0 < Y ∧ 0 ≤ D ∧ g < I+D*u ∧ f < I+D*v
instance (b : ℕ) (s r d w L l h u v g f e F : ℚ) (box : Bool) (n : ℕ) :
    Decidable (pays b s r d w L l h u v g f e F box n) := by unfold pays; infer_instance

lemma cast_base (b : ℕ) (s r d w L l h A Y D e F : ℚ) (box : Bool) :
    ((base b s r d w L l h A Y D e F box : ℚ):ℝ) =
      base b (s:ℝ) r d w L l h A Y D e F box := by cases box <;> simp [base]

lemma pay {b n : ℕ} {s r d w L l h u v g f e F : ℚ} {a y X : ℝ} {box : Bool}
    (hb : 2 ≤ b) (hs : 0 < (s:ℝ)) (hr : 0 ≤ (r:ℝ)) (hd : 0 ≤ (d:ℝ))
    (hw : 0 ≤ (w:ℝ)) (hL : 0 ≤ (L:ℝ)) (hal : (l:ℝ) ≤ a) (hah : a ≤ h)
    (hy : 0 < y) (hya : y ≤ a) (he : (e:ℝ) ≤ y) (hF : box=true → y ≤ F) (hp : pays b s r d w L l h u v g f e F box n)
    (hu : (u:ℝ) ≤ X) (hv : X ≤ v) (hu0 : 0 ≤ (u:ℝ))
    (U : ℝ) (hvU : (v:ℝ) ≤ U)
    (hg : ColoringDense.edge L U u g) (hf : ColoringDense.edge L U v f) :
    let H := b*a-((b:ℝ)-1)*y
    X ≤ H → ∀ Z : ℝ, 0 ≤ Z → Z ≤ U →
      (1+(L:ℝ)*Z)*ColoringHarmonic.phi (Z-X) <
        (b*((r:ℝ)*a⁻¹+(d:ℝ)*((s:ℝ)+a)⁻¹)+(w:ℝ)*(b*((b:ℝ)-1)/y)+L)*((s:ℝ)+a)^b := by
  obtain ⟨hA,hY,hD,hg',hf'⟩ := hp
  let D : ℝ := ColoringPlane.slope n
  let I := base b (s:ℝ) r d w L l h (ax n) (py n) D e F box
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
  exact (lt_of_le_of_lt h2 h3).trans_le (coloring_profile_box_lower
    (A:=(ax n:ℝ)) (Y:=(py n:ℝ)) (D:=D) hb hs hr hd hw hL
      (by exact_mod_cast hA) (by exact_mod_cast hY) hal hah hy hya he hF)
end ColoringBox

set_option maxHeartbeats 3000000
namespace ColoringBox
open ColoringPlane

def top {K : Type} [Field K] [LinearOrder K] (b : ℕ) (r R hi : K) : K :=
  let v := min R (hi/b)
  (1-r)*v/(1-v)

lemma limits {t b : ℕ} {r P R lo hi M a : ℝ}
    (hb : 2 ≤ b) (hloP : r ≤ P) (hhiP : P ≤ R) (hr : R < 1) (ha : 0 < a) (hsa : 1-P+a ≤ 1)
    (hlo : lo ≤ M) (hhi : M ≤ hi) (hl : b*(a/(1-P+a)) ≤ M)
    (hu : M ≤ b*(a/(1-P+a))+((t:ℝ)-b)*P) (hbt : b ≤ t) :
    first t b R lo ≤ a ∧ a ≤ top b r R hi := by
  let q := 1-P+a
  let v := max 0 ((lo-((t:ℝ)-b)*R)/b)
  let V := min R (hi/b)
  have hs := sub_pos.mpr (hhiP.trans_lt hr)
  have hbt' : (b:ℝ) ≤ t := by exact_mod_cast hbt
  have hq : 0 < q := add_pos hs ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : a/q ≤ R := by
    change q ≤ 1 at hsa
    have h := div_le_div_of_nonneg_left hs.le hq hsa
    rw [div_one] at h
    have eq : a/q+(1-P)/q=1 := by unfold q; field_simp; ring
    linarith
  have hm : v ≤ a/q := max_le (by positivity) ((div_le_iff₀ hb').mpr (by
    change M ≤ b*(a/q)+_ at hu
    linarith only [hu,hlo,mul_le_mul_of_nonneg_left hhiP (sub_nonneg.mpr hbt')]))
  have hn : a/q ≤ V := le_min he ((le_div_iff₀ hb').mpr (by
    change (b:ℝ)*(a/q) ≤ M at hl
    linarith only [hl,hhi]))
  have hv : v < 1 := hm.trans_lt (he.trans_lt hr)
  have hV : V < 1 := lt_of_le_of_lt (min_le_left _ _) hr
  change (1-R)*v/(1-v) ≤ a ∧ a ≤ (1-r)*V/(1-V)
  rw [div_le_iff₀ (sub_pos.mpr hv),le_div_iff₀ (sub_pos.mpr hV)]
  have h2 : 0 ≤ V := (div_nonneg ha.le hq.le).trans hn
  rw [le_div_iff₀ hq] at hm
  rw [div_le_iff₀ hq] at hn
  unfold q at hm hn
  have h1 : 0 ≤ v := le_max_left _ _
  constructor
  · linarith only [hm,mul_le_mul_of_nonneg_right hhiP h1]
  linarith only [hn,mul_le_mul_of_nonneg_right hloP h2]

structure Node where
  x : ℚ
  g : ℚ
  p : ℚ
  planes : List ℕ

structure Tile where
  hi : ℚ
  d : ℚ
  w : ℚ
  L : ℚ
  nodes : List Node

def price (t : ℕ) (z : Tile) := (1-z.d*z.hi-z.w*(t*((t:ℚ)-1)))/t

def priceOK (t b : ℕ) (r R lo e F : ℚ) (box : Bool) (z : Tile) (p : Node) (v f : ℚ) (n : ℕ) : Prop :=
  pays b (1-R) (price t z) z.d z.w z.L (max e (first t b R lo)) (top b r R z.hi)
    p.x v p.g f e F box n
instance (t b : ℕ) (r R lo e F : ℚ) (box : Bool) (z : Tile) (p : Node) (v f : ℚ) (n : ℕ) :
    Decidable (priceOK t b r R lo e F box z p v f n) := by unfold priceOK; infer_instance

def each (t : ℕ) (r R lo e : ℚ) (z : Tile) (p : Node) (v f : ℚ) (b : ℕ) : List ℕ → Bool
  | [] => decide (t < b)
  | n::ns => decide (priceOK t b r R lo e 0 false z p v f n) && each t r R lo e z p v f (b+1) ns

def allPlanes (t : ℕ) (r R lo e F : ℚ) (z : Tile) (p : Node) (v f : ℚ) : Bool :=
  match p.planes with
  | n::m::ns => decide (priceOK t 2 r R lo e F true z p v f n) &&
      decide (priceOK t 2 r R lo (2*e) 0 false z p v f m) && each t r R lo e z p v f 3 ns
  | _ => false

def step (t : ℕ) (r R lo e F : ℚ) (z : Tile) (p : Node) (v f : ℚ) : Prop :=
  0 ≤ p.x ∧ p.x ≤ v ∧ knot z.L (z.hi/2) p.x p.g p.p ∧
    allPlanes t r R lo e F z p v f = true
instance (t : ℕ) (r R lo e F : ℚ) (z : Tile) (p : Node) (v f : ℚ) :
    Decidable (step t r R lo e F z p v f) := by unfold step; infer_instance

def check (t : ℕ) (r R lo e F : ℚ) (z : Tile) (l : ℚ) : List Node → Bool
  | [] => false
  | [p] => decide (p.x ≤ l ∧ step t r R lo e F z p (z.hi/2) (1+z.L*(z.hi/2)))
  | p::q::ps => decide (p.x ≤ l ∧ step t r R lo e F z p q.x q.g) &&
      check t r R lo e F z q.x (q::ps)

def cell (t : ℕ) (r R lo e F : ℚ) (z : Tile) : Prop :=
  0 ≤ price t z ∧ 0 ≤ z.d ∧ 0 ≤ z.w ∧ 0 ≤ z.L ∧ z.hi/2 ≤ 5 ∧
    check t r R lo e F z e z.nodes = true
instance (t : ℕ) (r R lo e F : ℚ) (z : Tile) :
    Decidable (cell t r R lo e F z) := by unfold cell; infer_instance

end ColoringBox

set_option maxHeartbeats 3000000
namespace ColoringBox
open ColoringPlane
lemma member {t b i : ℕ} {r R lo e v f : ℚ} {z : Tile} {p : Node} {ns : List ℕ}
    (h : each t r R lo e z p v f i ns = true) (h1 : i ≤ b) (h2 : b ≤ t) :
    ∃ n, priceOK t b r R lo e 0 false z p v f n := by
  induction ns generalizing i with
  | nil => simp [each] at h; omega
  | cons n ns ih =>
    rw [each,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h1.eq_or_lt with e|e
    · subst i; exact ⟨n,h.1⟩
    exact ih h.2 e

lemma pick {t b : ℕ} {r R lo e F v f : ℚ} {z : Tile} {p : Node} {y x : ℝ}
    (h : allPlanes t r R lo e F z p v f = true)
    (hb : 2 ≤ b) (ht : b ≤ t) (hx : 0 < x) (he : (e:ℝ) ≤ x) (hF : x ≤ F)
    (hy : x ≤ y) (hint : b=2 → ∃ j : ℕ, y=j*x) :
    ∃ (n : ℕ) (A B : ℚ) (box : Bool), (A:ℝ) ≤ y ∧ (box=true → y ≤ (B:ℝ)) ∧ priceOK t b r R lo A B box z p v f n := by
  unfold allPlanes at h
  split at h
  next n m ns heq =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hb.eq_or_lt with h'|h'
    · subst b
      obtain ⟨j,rfl⟩ := hint rfl
      rcases lt_or_ge j 2 with hj|hj
      · have hj' : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
        exact ⟨n,e,F,true,he.trans hy,fun _ =>
          (mul_le_of_le_one_left hx.le hj').trans hF,h.1.1⟩
      exact ⟨m,2*e,0,false,by
        push_cast
        exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hx.le),
        by simp,h.1.2⟩
    obtain ⟨k,hk⟩ := ColoringBox.member h.2 h' ht
    exact ⟨k,e,0,false,he.trans hy,by simp,hk⟩
  simp at h

lemma bounds {t : ℕ} {r R lo e F l : ℚ} {z : Tile} {p : Node} {ps : List Node}
    (h : check t r R lo e F z l (p::ps) = true) :
    p.x ≤ z.hi/2 ∧ knot z.L (z.hi/2) p.x p.g p.p := by
  induction ps generalizing p l with
  | nil =>
    rw [check,decide_eq_true_eq] at h
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  | cons q ps ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.2.2.1.trans (ih h.2).1,h.1.2.2.2.1⟩

lemma locate {t : ℕ} {r R lo e F l : ℚ} {z : Tile} {ps : List Node} {X : ℝ}
    (h : check t r R lo e F z l ps = true)
    (hL : 0 ≤ (z.L:ℝ)) (hu : ((z.hi/2:ℚ):ℝ) ≤ 5)
    (hx : (l:ℝ) ≤ X) (hx' : X ≤ ((z.hi/2:ℚ):ℝ)) :
    ∃ (p : Node) (v f : ℚ), allPlanes t r R lo e F z p v f = true ∧
      (p.x:ℝ) ≤ X ∧ X ≤ v ∧ 0 ≤ (p.x:ℝ) ∧ (v:ℝ) ≤ ((z.hi/2:ℚ):ℝ) ∧
      ColoringDense.edge z.L ((z.hi/2:ℚ):ℝ) p.x p.g ∧
      ColoringDense.edge z.L ((z.hi/2:ℚ):ℝ) v f := by
  induction ps generalizing l with
  | nil => simp [check] at h
  | cons p ps ih =>
    have ⟨hp,hk⟩ := bounds h
    have hp' := (Rat.cast_le (K:=ℝ)).mpr hp
    cases ps with
    | nil =>
      rw [check,decide_eq_true_eq] at h
      obtain ⟨h0,h1,_,_,h2⟩ := h
      have hh : 0 ≤ (p.x:ℝ) := by exact_mod_cast h1
      refine ⟨p,_,_,h2,((Rat.cast_le (K:=ℝ)).mpr h0).trans hx,hx',hh,le_rfl,
        knot_edge hk hL hu hh hp',?_⟩
      intro Y _ hY
      rw [ColoringHarmonic.phi,if_pos (sub_nonpos.mpr hY),mul_one]
      push_cast at hY ⊢
      gcongr
    | cons q ps =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨h0,h1,h2,_,h3⟩,h4⟩ := h
      rcases le_total X (q.x:ℝ) with hq|hq
      · have ⟨hv,hf⟩ := bounds h4
        have hh : 0 ≤ (p.x:ℝ) := by exact_mod_cast h1
        have hv' := (Rat.cast_le (K:=ℝ)).mpr hv
        exact ⟨p,_,_,h3,((Rat.cast_le (K:=ℝ)).mpr h0).trans hx,hq,hh,hv',
          knot_edge hk hL hu hh hp',knot_edge hf hL hu
            (hh.trans ((Rat.cast_le (K:=ℝ)).mpr h2)) hv'⟩
      exact ih h4 hq

end ColoringBox

set_option maxHeartbeats 3500000
namespace ColoringBox

lemma inc {b : ℕ} {a y q Q r d w L : ℝ} (hb : 2 ≤ b) (ha : 0 < a) (hy : 0 < y)
    (hq : 0 < q) (hqQ : q ≤ Q) (hr : 0 ≤ r) (hd : 0 ≤ d) (hw : 0 ≤ w) (hL : 0 ≤ L) :
    (b*(r*a⁻¹+d*q⁻¹)+w*(b*((b:ℝ)-1)/y)+L)*q^b ≤
    (b*(r*a⁻¹+d*Q⁻¹)+w*(b*((b:ℝ)-1)/y)+L)*Q^b := by
  have hQ := hq.trans_le hqQ
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  let D := b*(r*a⁻¹)+w*(b*((b:ℝ)-1)/y)+L
  have hD : 0 ≤ D := by
    have : 0 ≤ (b:ℝ)-1 := by linarith
    unfold D
    positivity
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqQ b) hD
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqQ (b-1))
    (by positivity : 0 ≤ b*d)
  have eq (x : ℝ) (hx : 0 < x) : x^(b-1)=x⁻¹*x^b := by
    rw [show x^b=x*x^(b-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    rw [inv_mul_cancel_left₀ hx.ne']
  rw [eq q hq,eq Q hQ] at h2
  unfold D at h1
  linarith only [h1,h2]

end ColoringBox

theorem coloring_profile_box_cell {t c : ℕ} {z : ColoringBox.Tile} {r R lo e F : ℚ}
    {x M : ℝ} (ht : 4 ≤ t) (hr : R < 1) (hx : 0 < x) (he : (e:ℝ) ≤ x) (hF : x ≤ F)
    (hp : (r:ℝ) ≤ c*x) (hp' : c*x ≤ (R:ℝ))
    (hc : ColoringBox.cell t r R lo e F z)
    (hm : (lo:ℝ) ≤ M) (hm' : M ≤ z.hi) : coloring_profile_factor_test t c x M := by
  obtain ⟨hr0,hd,hw,hL,hu,hcheck⟩ := hc
  let U := z.hi/2
  let s := 1-R
  let p := ColoringBox.price t z
  let S := 1-c*x
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hR : (R:ℝ) < 1 := by exact_mod_cast hr
  have hs : 0 < (s:ℝ) := by unfold s; push_cast; linarith
  have hsS : (s:ℝ) ≤ S := by unfold s S; push_cast; linarith
  have hS := hs.trans_le hsS
  have hrr : 0 ≤ (p:ℝ) := by exact_mod_cast hr0
  have hd' : 0 ≤ (z.d:ℝ) := by exact_mod_cast hd
  have hw' : 0 ≤ (z.w:ℝ) := by exact_mod_cast hw
  have hL' : 0 ≤ (z.L:ℝ) := by exact_mod_cast hL
  have hU : (U:ℝ) ≤ 5 := by unfold U; exact_mod_cast hu
  refine ⟨p,z.w,z.d,z.L,hrr,hw',hL',?_,?_⟩
  · unfold p ColoringBox.price
    push_cast
    rw [div_mul_cancel₀ _ ht0.ne']
    linarith only [mul_le_mul_of_nonneg_left hm' hd']
  intro b hb hbt a y X hxy hya hsa hint hl hh _ hax hxu
  have hy := hx.trans_le hxy
  have ha := hy.trans_le hya
  have hx0 := (ha.trans_le hax).le
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hsq := add_pos hS ha
  have hq2 : (2:ℝ) ≤ b/(S+a) := (le_div_iff₀ hsq).mpr (by
    change S+a ≤ 1 at hsa; linarith)
  have hxu' : X ≤ (U:ℝ) := by
    change X ≤ (M-((b:ℝ)/(S+a)-2)*x)/2 at hxu
    unfold U; push_cast
    linarith only [hxu,hm',mul_nonneg (sub_nonneg.mpr hq2) hx.le]
  have hh' : M ≤ b*(a/(1-c*x+a))+((t:ℝ)-b)*(c*x) := by
    rwa [sub_sub_cancel] at hh
  obtain ⟨ll,uu⟩ := ColoringBox.limits hb hp hp' hR ha hsa hm hm' hl hh' hbt
  have hal : ((ColoringPlane.first t b R lo : ℚ):ℝ) ≤ a := by
    simpa [ColoringPlane.first] using ll
  have hah : a ≤ ((ColoringBox.top b r R z.hi : ℚ):ℝ) := by
    simpa [ColoringBox.top] using uu
  let H := b*a-((b:ℝ)-1)*y
  have hH : (e:ℝ) ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hya (Nat.cast_nonneg (α:=ℝ) b),he,hxy]
  let Z := min H (U:ℝ)
  have hz : Z ≤ H := min_le_left _ _
  have hzU : Z ≤ U := min_le_right _ _
  have hz0 : (e:ℝ) ≤ Z := le_min hH (he.trans (hxy.trans (hya.trans (hax.trans hxu'))))
  obtain ⟨node,_,_,hn,hl',hu',hx',hv,hg,hf⟩ := ColoringBox.locate hcheck hL' hU hz0 hzU
  obtain ⟨n,A,B,box,hAy,hBy,hp0⟩ := ColoringBox.pick hn hb hbt hx he hF hxy hint
  have hal' : ((max A (ColoringPlane.first t b R lo):ℚ):ℝ) ≤ a := by
    rw [Rat.cast_max]
    exact max_le (hAy.trans hya) hal
  have main := ColoringBox.pay hb hs hrr hd' hw' hL' hal' hah hy hya hAy hBy hp0
    hl' hu' hx' U hv hg hf hz X hx0 hxu'
  have heq : ColoringHarmonic.phi (X-Z) =
      ColoringHarmonic.phi (X-b*a+((b:ℝ)-1)*y) := by
    rw [show X-b*a+((b:ℝ)-1)*y=X-H by unfold H; ring]
    rcases le_total H (U:ℝ) with h|h
    · rw [show Z=H from min_eq_left h]
    rw [show Z=(U:ℝ) from min_eq_right h,ColoringHarmonic.phi,ColoringHarmonic.phi,
      if_pos (sub_nonpos.mpr hxu'),if_pos (sub_nonpos.mpr (hxu'.trans h))]
  rw [heq] at main
  have h0 := main.trans_le (ColoringBox.inc hb ha hy (add_pos hs ha)
    (add_le_add_left hsS a) hrr hd' hw' hL')
  have goal := (div_lt_iff₀ (pow_pos hsq b)).mpr h0
  rw [mul_div_assoc] at goal
  refine ⟨(p:ℝ)*a⁻¹+z.d*(S+a)⁻¹,p*((S+a)/a)^2+z.d,?_,goal.le,fun _ => goal⟩
  intro j hj _
  have hxj : 0 < (j:ℝ) := by exact_mod_cast hj
  have h1 := mul_le_mul_of_nonneg_left (ColoringFactor.inverse_line hS ha (mul_pos hxj hx)) hrr
  unfold S at h1 ⊢
  linarith only [h1]

set_option maxHeartbeats 2600000
namespace ColoringBox

def bracket (t c : ℕ) (e F : ℚ) : Prop :=
  0 < e ∧ c*F < 1 ∧ e ≤ F ∧
    ((List.range c).all fun j => decide (j*e < (1-((c:ℚ)-j)*e)^t)) = true ∧
    ((List.range c).any fun j => decide ((1-((c:ℚ)-j)*F)^t < j*F)) = true
instance (t c : ℕ) (e F : ℚ) : Decidable (bracket t c e F) := by unfold bracket; infer_instance

lemma radius {t c : ℕ} {e F : ℚ} {x : ℝ} (h : bracket t c e F)
    (hx : 0 < x) (hcx : c*x < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*x ≤ (1-((c:ℝ)-j)*x)^t)
    (heq : ∃ j : ℕ, j < c ∧ (j:ℝ)*x = (1-((c:ℝ)-j)*x)^t) :
    (e:ℝ) ≤ x ∧ x ≤ F := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have he : 0 < (e:ℝ) := by exact_mod_cast h0
  have heF : (e:ℝ) ≤ F := by exact_mod_cast h2
  have hf : (c:ℝ)*F < 1 := by exact_mod_cast h1
  have go (j : ℕ) (hj : j < c) (u v : ℝ) (hu : 0 < u) (hv : c*v < 1)
      (hlo : (1-((c:ℝ)-j)*u)^t ≤ j*u)
      (hhi : (j:ℝ)*v < (1-((c:ℝ)-j)*v)^t) : v < u := by
    by_contra! h
    have h' : (j:ℝ) < c := by exact_mod_cast hj
    have hp : 0 ≤ 1-((c:ℝ)-j)*v := by
      linarith only [hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (hu.le.trans h)]
    have hpow := pow_le_pow_left₀ hp (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h'.le)) 1) t
    exact (hhi.trans_le (hpow.trans hlo)).not_ge (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  constructor
  · obtain ⟨j,hj,hj'⟩ := heq
    have hlo := of_decide_eq_true (List.all_eq_true.mp h3 j (List.mem_range.mpr hj))
    exact (go j hj x e hx ((mul_le_mul_of_nonneg_left heF (Nat.cast_nonneg _)).trans_lt hf)
      hj'.ge (by simpa using (Rat.cast_lt (K:=ℝ)).mpr hlo)).le
  obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp h4
  have hjc := List.mem_range.mp hj
  by_contra! h
  have h' : (j:ℝ) < c := by exact_mod_cast hjc
  have hp : 0 ≤ 1-((c:ℝ)-j)*x := by
    linarith only [hcx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hx.le]
  have hpow := pow_le_pow_left₀ hp (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr h'.le)) 1) t
  have hi : (1-((c:ℝ)-j)*F)^t < (j:ℝ)*F := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true hj')
  exact ((hcore j hjc).trans_lt (hpow.trans_lt hi)).not_ge
    (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))

def cover (t c : ℕ) (e F lo : ℚ) : List Tile → Bool
  | [] => decide (t*(c*F) ≤ lo)
  | z::zs => decide (cell t (c*e) (c*F) lo e F z) && cover t c e F z.hi zs

def bundle (t c : ℕ) (e F lo : ℚ) (zs : List Tile) : Prop :=
  4 ≤ t ∧ bracket t c e F ∧ cover t c e F lo zs = true
instance (t c : ℕ) (e F lo : ℚ) (zs : List Tile) :
    Decidable (bundle t c e F lo zs) := by unfold bundle; infer_instance

end ColoringBox

theorem coloring_profile_box_bundle {t c : ℕ} {e F lo : ℚ} {zs : List ColoringBox.Tile} {x M : ℝ}
    (h : ColoringBox.bundle t c e F lo zs)
    (hx : 0 < x) (hcx : c*x < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*x ≤ (1-((c:ℝ)-j)*x)^t)
    (heq : ∃ j : ℕ, j < c ∧ (j:ℝ)*x = (1-((c:ℝ)-j)*x)^t)
    (hm : (lo:ℝ) < M) (hm' : M ≤ t*(c*x)) :
    coloring_profile_factor_test t c x M := by
  obtain ⟨ht,hb,hh⟩ := h
  have ⟨he,hF⟩ := ColoringBox.radius hb hx hcx hcore heq
  have hp : ((c*e:ℚ):ℝ) ≤ c*x := by push_cast; gcongr
  have hp' : c*x ≤ ((c*F:ℚ):ℝ) := by push_cast; gcongr
  induction zs generalizing lo with
  | nil =>
    rw [ColoringBox.cover,decide_eq_true_eq] at hh
    have hg : (t:ℝ)*((c*F:ℚ):ℝ) ≤ lo := by exact_mod_cast hh
    exact False.elim (hm.not_ge (hm'.trans
      ((mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)).trans hg)))
  | cons z zs ih =>
    rw [ColoringBox.cover,Bool.and_eq_true,decide_eq_true_eq] at hh
    rcases le_or_gt M (z.hi:ℝ) with h1|h1
    · exact coloring_profile_box_cell ht hb.2.1 hx he hF hp hp' hh.1 hm.le h1
    exact ih h1 hh.2

import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedSharpIff
import AFTD.Kb.Tcs.FlatTransverseGroupPositive
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_binary_residue_close

Topic: quantum   Node: eea5b3b94ddc

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

For an integer negative Walsh eigenfunction of eigenvalue −32, nonnegative off zero, with value −6 there, assume there is no star in the sense of ProbeSpace.Star. Then two distinct commuting positions of weight two have a sum of weight two.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

class Polar (G : Type) [AddCommGroup G] where
  χ : G → G → ℤ
  symm (x y) : χ x y = χ y x
  alternate (x) : χ x x = 1
  dist (x y z) : χ x (y+z) = χ x y * χ x z
  inj (x) : (∀ y, χ x y = 1) → x = 0

export Polar (χ)

variable {G : Type} [AddCommGroup G] [Polar G]
lemma cs (x y : G) : χ x y = χ y x := Polar.symm _ _
@[simp] lemma diag (x : G) : χ x x = 1 := Polar.alternate _
lemma cr (x y z : G) : χ x (y+z) = χ x y * χ x z := Polar.dist _ _ _
lemma cl (x y z : G) : χ (x+y) z = χ x z * χ y z := by rw [cs,cr,cs z x,cs z y]
@[simp] lemma cz (x : G) : χ x 0 = 1 := by
  simpa using (cr x x 0).symm
@[simp] lemma zc (x : G) : χ 0 x = 1 := by rw [cs,cz]
@[simp] lemma c2 (x y : G) : χ x y * χ x y = 1 := by
  have h := diag (x+y)
  rw [cl,cr,cr,diag,diag,cs y x,mul_one,one_mul] at h
  exact h
lemma signs (x y : G) : χ x y = 1 ∨ χ x y = -1 := by
  have h : (χ x y-1)*(χ x y+1)=0 := by nlinarith [c2 x y]
  rcases mul_eq_zero.mp h with a|a <;> omega
@[simp] lemma two (x : G) : x+x=0 := Polar.inj _ (by intro y; rw [cl,c2])
@[simp] lemma neg (x : G) : -x=x := by exact neg_eq_of_add_eq_zero_left (two x)
@[simp] lemma dup (x y : G) : x+(x+y)=y := by rw [← add_assoc,two,zero_add]
@[simp] lemma dup' (x y : G) : x+y+y=x := by rw [add_assoc,two,add_zero]
@[simp] lemma addz {x y : G} : x+y=0 ↔ x=y := by rw [← eq_neg_iff_add_eq_zero,neg]
lemma away {x : G} (hx : x ≠ 0) : ∃ y, χ x y = -1 := by
  by_contra! h
  exact hx (Polar.inj _ fun y => (signs x y).resolve_right (h y))
lemma apart {x y : G} (h : χ x y = -1) : x≠0 ∧ y≠0 ∧ x≠y := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp at h

variable [Fintype G]
def ft (f : G → ℤ) (x : G) : ℤ := ∑ y, χ x y * f y
def eig (n : ℤ) (f : G → ℤ) : Prop := ∀ x, ft f x = -n*f x
def Net (n t : ℤ) (f : G → ℤ) : Prop :=
  eig n f ∧ f 0 = -t ∧ ∀ x, x ≠ 0 → 0 ≤ f x

lemma shift (f : G → ℤ) (a : G) : ∑ x, f (x+a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f
lemma ft_shift (f : G → ℤ) (a x : G) :
    ft (fun y => f (y+a)) x = χ x a * ft f x := by
  unfold ft
  rw [← shift (fun y => χ x y * f (y+a)) a,mul_sum]
  simp only [cr,dup',mul_assoc,mul_left_comm,mul_comm]
lemma ortho (x : G) : ∑ y, χ x y = if x=0 then (Fintype.card G:ℤ) else 0 := by
  by_cases h : x=0
  · simp [h]
  obtain ⟨a,ha⟩ := away h
  have e := shift (χ x) a
  simp only [cr,ha,mul_neg,mul_one,sum_neg_distrib] at e
  rw [if_neg h]
  omega
lemma ft_twice (f : G → ℤ) (x : G) : ft (ft f) x = (Fintype.card G:ℤ)*f x := by
  simp only [ft,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← sum_mul]
  have e (z : G) : ∑ y, χ x y * χ y z =
      if x=z then (Fintype.card G:ℤ) else 0 := by
    simpa only [cl,cs z _,addz] using ortho (x+z)
  simp [e,ite_mul]
lemma total {n t : ℤ} {f : G → ℤ} (h : Net n t f) :
    (∑ x, f x)= n*t := by simpa [ft,h.2.1] using h.1 0

def front (a b : G) : AddSubgroup G where
  carrier := {x | χ a x=1 ∧ χ b x=1}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨e,g⟩ ⟨j,k⟩
    exact ⟨by rw [cr,e,j,one_mul],by rw [cr,g,k,one_mul]⟩
  neg_mem' := by intro x hx; rwa [neg]
abbrev Face (a b : G) := ↥(front a b)
variable {a b : G}
lemma near (x : Face a b) : χ a (x:G) = 1 ∧ χ b (x:G) = 1 := x.property

def tag (a : G) (s : Bool) := if s then a else 0
def lift (a b : G) (p : Bool × Bool × Face a b) : G :=
  (p.2.2:G) + tag a p.1 + tag b p.2.1
lemma test_lift (ab : χ a b = -1) (p : Bool × Bool × Face a b) :
    χ a (lift a b p) = SignedChart.val p.2.1 ∧
      χ b (lift a b p) = SignedChart.val p.1 := by
  rcases p with ⟨i,j,x⟩
  cases i <;> cases j <;> simp [lift,tag,cl,cr,(near x).1,(near x).2,ab,
    show χ b a = -1 from (cs b a).trans ab,SignedChart.val]

def cut (ab : χ a b = -1) : (Bool × Bool × Face a b) ≃ G :=
  Equiv.ofBijective (lift a b) (by
    constructor
    · rintro ⟨i,j,x⟩ ⟨k,l,y⟩ h
      have e := test_lift ab (i,j,x)
      rw [h,(test_lift ab _).1,(test_lift ab _).2] at e
      have e1 : k=i := SignedChart.val_inj e.2
      have e2 : l=j := SignedChart.val_inj e.1
      subst k l
      have s : (x:G) = (y:G) := add_right_cancel (add_right_cancel h)
      rw [Subtype.ext s]
    · intro x
      let i := SignedChart.flipBit (χ b x)
      let j := SignedChart.flipBit (χ a x)
      have e : χ b x * χ b (tag a i) = 1 := by
        rcases signs b x with z|z <;> simp [tag,i,SignedChart.flipBit,z,(cs b a).trans ab]
      have g : χ a x * χ a (tag b j) = 1 := by
        rcases signs a x with z|z <;> simp [tag,j,SignedChart.flipBit,z,ab]
      let y := x+tag b j+tag a i
      have m : y ∈ front a b := by
        have aa : χ a (tag a i)=1 := by cases i <;> simp [tag]
        have bb : χ b (tag b j)=1 := by cases j <;> simp [tag]
        change χ a y=1 ∧ χ b y=1
        simp only [y,cr,aa,bb,g,e,mul_one,and_self]
      exact ⟨(i,j,⟨y,m⟩),by simp [lift,y]⟩)

def inside (ab : χ a b= -1) : Polar (Face a b) where
  χ x y := χ (x:G) (y:G)
  symm x y := cs _ _
  alternate x := diag _
  dist x y z := cr _ _ _
  inj x h := by
    apply Subtype.ext
    refine Polar.inj (x:G) fun y => ?_
    obtain ⟨⟨i,j,z⟩,rfl⟩ := (cut ab).surjective y
    change χ (x:G) (lift a b (i,j,z)) = 1
    cases i <;> cases j <;> simp [lift,tag,cr,show χ (x:G) (z:G)=1 from h z,
      (cs (x:G) a).trans (near x).1,(cs (x:G) b).trans (near x).2]

lemma face_size (ab : χ a b = -1) :
    Fintype.card G = 4*Fintype.card (Face a b) := by
  rw [← Fintype.card_congr (cut ab)]
  simp [Fintype.card_prod]
  <;> ring

lemma quad_sum (ab : χ a b = -1) (f : G → ℤ) :
    ∑ x, f x =
      ∑ x : Face a b, (f x + f (x+a) + f (x+b) + f (x+a+b)) := by
  rw [← Equiv.sum_comp (cut ab) f]
  have e (p : Bool × Bool × Face a b) : cut ab p=lift a b p := rfl
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,e,lift,tag,
    if_true,Bool.false_eq_true,if_false,add_zero,sum_add_distrib]
  ring

def down (a b : G) (f : G → ℤ) (x : Face a b) := f x + f (x+a)

lemma fold {n t : ℤ} {f : G → ℤ} (h : Net (2*n) t f) (ab : χ a b = -1) :
    letI := inside ab
    Net n (t-f a) (down a b f) := by
  letI := inside ab
  refine ⟨?_,?_,?_⟩
  · intro x
    have p (i : Face a b) : χ (i:G) a = 1 := (cs _ _).trans (near i).1
    have q (i : Face a b) : χ (i:G) b = 1 := (cs _ _).trans (near i).2
    have s : ft f (x:G)+ft f (x+a) =
        2*(∑ y : Face a b, χ (x:G) (y:G)*(f y+f (y+a))) := by
      rw [ft,ft,quad_sum ab,quad_sum ab,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      simp only [cl,cr,p,q,(near y).1,diag,ab]
      ring
    change ∑ y : Face a b, χ (x:G) (y:G)*(f y+f (y+a)) = -n * (f x + f (x+a))
    linarith only [s,h.1 (x:G),h.1 (x+a)]
  · simp [down,h.2.1]; ring
  · intro x hx
    have ne : (x:G) ≠ 0 := fun z => hx (Subtype.ext z)
    have nn : (x:G)+a ≠ 0 := fun z => by
      have w := (near x).2
      rw [addz.mp z,cs,ab] at w
      contradiction
    exact add_nonneg (h.2.2 _ ne) (h.2.2 _ nn)
end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

lemma bound (h : Net n t f) (hn : 0<n) {x : G} (hx : x≠0) : f x ≤ t := by
  let g := fun y => (1+χ x y)*f y
  have e : ∑ y,g y=n*t-n*f x := by
    simp only [g,add_mul,one_mul,sum_add_distrib,total h]
    rw [← ft,h.1]
    ring
  have k : ∑ y, ((if y=0 then -2*t else 0)+(if y=x then 2*f x else 0)) ≤ ∑ y, g y := by
    refine sum_le_sum fun y _ => ?_
    by_cases a : y=0
    · simp [a,h.2.1,Ne.symm hx,g]
    by_cases b : y=x
    · simp [b,hx,g]
    rw [if_neg a,if_neg b,add_zero]
    exact mul_nonneg (by rcases signs x y with j|j <;> omega) (h.2.2 _ a)
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),if_pos (mem_univ _),e] at k
  apply le_of_mul_le_mul_left _ (show 0<n+2 by omega)
  linarith

lemma satellite (h : Net n t f) (hn : 0<n) (ht : 0<t) :
    ∃ x, x≠0 ∧ 0 < f x := by
  by_contra! e
  have y : ∑ x, f x ≤ 0 := sum_nonpos fun x _ => by
    by_cases z : x=0
    · rw [z,h.2.1];omega
    exact e x z
  rw [total h] at y
  exact (mul_pos hn ht).not_ge y

def pile (f : G → ℤ) (t : ℤ) (x : G) : ℤ := f x + if x=0 then t else 0
lemma pile_zero (h : Net n t f) : pile f t 0 = 0 := by simp [pile,h.2.1]
lemma pile_sum (h : Net n t f) : (∑ x, pile f t x)=(n+1)*t := by
  simp [pile,sum_add_distrib,total h]
  <;> ring
lemma pile_off {x : G} (hx : x≠0) : pile f t x=f x := by simp [pile,hx]
lemma pile_nonneg (h : Net n t f) (x : G) : 0 ≤ pile f t x := by
  by_cases z : x=0
  · simp [z,pile_zero h]
  rw [pile_off z]
  exact h.2.2 x z

lemma convolution (h : eig n f) (x : G) :
    (∑ y, f y * f (x+y)) = ∑ y, χ x y * f y^2 := by
  have t : ∑ y, f y*ft f (x+y) = ∑ y, χ x y * f y * ft f y := by
    simp only [ft,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [cl,cs z y]
    ring
  unfold eig at h
  simp_rw [h] at t
  by_cases a : n=0
  · have z (y : G) : f y=0 := by
      have e := ft_twice f y
      have t : ft f = fun _ => 0 := funext fun i => by simp [h i,a]
      rw [t] at e
      have u : (0:ℤ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
      simpa [ft,u.ne'] using e.symm
    simp [z]
  apply mul_left_cancel₀ (neg_ne_zero.mpr a)
  simp only [mul_sum]
  convert t using 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma hits (h : Net n t f) (hs : ∀ x, x≠0 → f x ≤ 1) (x : G) (hx : x≠0) :
    (∑ y, pile f t y * pile f t (x+y)) = t^2+t-(n-2*t)*f x := by
  have e (y : G) : f y ^ 2 = f y + if y=0 then t^2+t else 0 := by
    by_cases z : y=0
    · rw [z,h.2.1,if_pos rfl];ring
    rw [if_neg z]
    have v := h.2.2 y z
    have b := hs y z
    rcases show f y=0 ∨ f y=1 from by omega with a|a <;> rw [a] <;> norm_num
  have k := convolution h.1 x
  simp only [e,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,
    cz,one_mul] at k
  rw [← ft,h.1] at k
  have b (y : G) : pile f t y*pile f t (x+y) =
      f y*f (x+y)+(if y=0 then t*f x else 0)+(if y=x then t*f x else 0) := by
    by_cases z : y=0
    · simp [pile,z,hx,Ne.symm hx]; ring
    by_cases w : y=x
    · simp [pile,w,hx]; ring
    simp [pile,z,w,Ne.symm w]
  simp only [b,sum_add_distrib,k,sum_ite_eq',mem_univ,if_true]
  ring

open SignedWalsh SignedChart SignedWord
lemma charts (G : Type) [AddCommGroup G] [Polar G] [Fintype G] :
    ∃ d, ∃ e : G ≃ Label d, ∀ x y : G, phase (rev d) (e x) (e y) = χ x y := by
  let E := (Fintype.equivFin G).symm
  let B : Fin (Fintype.card G) → Row (Fintype.card G) := fun i j => χ (E i) (E j)
  let K : Row (Fintype.card G) → Prop := fun v => ∃ i, B i=v
  have c : closed K := by
    refine ⟨⟨E.symm 0,?_⟩,?_⟩
    · ext; simp [B]
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨E.symm (E i + E j),by ext; simp [B,cl]⟩
  have s : form B := ⟨fun _ => diag _,fun _ _ => cs _ _,fun _ _ => signs _ _⟩
  obtain ⟨d,L,hi,hl,hk⟩ := coordinates c B s (fun i => ⟨i,rfl⟩)
  have b : Function.Bijective L := by
    constructor
    · intro i j hij
      have eq : B i=B j := by rw [← hl,← hl,hij]
      apply E.injective
      apply addz.mp
      refine Polar.inj _ fun y => ?_
      obtain ⟨l,rfl⟩ := E.surjective y
      rw [cl,show χ (E i) (E l) = χ (E j) (E l) from congrFun eq l,c2]
    · intro x
      obtain ⟨i,h⟩ := hk x
      exact ⟨i,hi ((hl i).trans h)⟩
  let e := E.symm.trans (Equiv.ofBijective L b)
  refine ⟨d,e,fun x y => ?_⟩
  obtain ⟨i,rfl⟩ := E.surjective x
  obtain ⟨j,rfl⟩ := E.surjective y
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.ofBijective_apply]
  exact congrFun (hl i) j

lemma odd_norm {k : ℕ} (hk : Odd k) (kp : 2 ≤ k) (h : Net ((2:ℤ)^k) t f) (ht : 0<t) : 4 ∣ ∑ x, f x^2 := by
  obtain ⟨d,e,he⟩ := charts G
  have hz : e 0=∅ := by
    by_contra hne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    have eq := he 0 (e.symm {rev d i})
    rw [Equiv.apply_symm_apply,zc] at eq
    have ee (j : Idx d) : (rev d j ∈ ({rev d i} : Label d)) ↔ j=i := by simp
    simp [phase,ee,hi] at eq
  let g := fun x => f (e.symm x)
  have ge (x : Label d) : ∑ y, phase (rev d) x y * g y = -((2:ℤ)^k)*g x := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [← Equiv.sum_comp e]
    simp only [he,g,Equiv.symm_apply_apply]
    exact h.1 z
  have v : d=k := SignedFold.dimension g (by simp [g,← hz,h.2.1,ht.ne']) ge
  subst d
  have hn := flat_signed_binary_negative_norm (rev k) (rtwice _) (rfree _) k
    (by simp [Idx,Fintype.card_prod,mul_comm]) hk kp g ge
  rw [← Equiv.sum_comp e] at hn
  simpa [g] using hn

lemma heavy (h : Net n t f)
    (hpar : n=8 ∧ (t=1 ∨ t=2)) :
    ∃ x, x≠0 ∧ 2≤f x := by
  by_contra! g
  have le : ∀ x, x≠0 → f x ≤ 1 := fun x hx => by have := g x hx; omega
  obtain ⟨rfl,u⟩ := hpar
  · have e (x : G) : f x^2 = f x + if x=0 then t^2+t else 0 := by
      by_cases z : x=0
      · rw [z,h.2.1,if_pos rfl];ring
      rw [if_neg z]
      have v := h.2.2 x z
      have b := le x z
      rcases show f x=0 ∨ f x=1 from by omega with a|a <;> rw [a] <;> norm_num
    have k := odd_norm (k:=3) (by decide) (by decide) h (by omega)
    simp only [e,sum_add_distrib,total h,sum_ite_eq',mem_univ,if_true] at k
    rcases u with rfl|rfl <;> norm_num at k

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

variable {a b : G}
open SignedChart
def wave (a b : G) (f : G → ℤ) (i j : Bool) (x : Face a b) :=
  f ((x:G) + tag b i) + val j * f ((x:G) + tag b i + a)

@[simp] lemma wave_zz (a b : G) (f : G → ℤ) : wave a b f false false = down a b f := by
  funext x
  simp [wave,tag,SignedChart.val,down]
lemma interchange {g : G → ℤ} (h : ∀ x, ft f x = -(2*n)*g x) (ab : χ a b = -1)
    (i j : Bool) :
    letI := inside ab
    ∀ x, ft (wave a b f i j) x = -n * wave a b g j i x := by
  letI := inside ab
  intro x
  let y := (x:G) + tag b j
  have p (z : Face a b) : χ (z:G) a=1 := (cs _ _).trans (near z).1
  have q (z : Face a b) : χ (z:G) b=1 := (cs _ _).trans (near z).2
  have e : ft f y + val i * ft f (y+a) = 2 * ft (wave a b f i j) x := by
    rw [ft,ft,quad_sum ab,quad_sum ab,ft,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    change _ = 2 * (χ (x:G) (z:G) * wave a b f i j z)
    cases i <;> cases j <;> simp only [wave,tag,SignedChart.val,y,cl,cr,diag,ab,(cs b a).trans ab,
      p,q,(near z).2,(near z).1,if_true,Bool.false_eq_true,if_false,add_zero,cz,zc,
      show (z:G)+b+a=(z:G)+a+b by ac_rfl] <;> ring
  rw [h,h] at e
  change _ = -n * (g y + val i * g (y+a))
  linarith
lemma pair_pos (ab : χ a b = -1) {x : Face a b} (hx : x ≠ 0) :
    (x:G) ≠ 0 ∧ (x:G)+a≠0 := by
  refine ⟨fun z => hx (Subtype.ext z),?_⟩
  intro e
  have w := (near x).2
  rw [addz.mp e,cs,ab] at w
  contradiction
lemma down_thin (h : Net n t f) (lt : ∀ x, x≠0 → f x ≤ 1)
    (ab : χ a b = -1) (x : Face a b) (hx : x ≠ 0) :
    down a b f x ≤ 2 := add_le_add (lt _ (pair_pos ab hx).1) (lt _ (pair_pos ab hx).2)
lemma wave_zero (h : Net n t f) (ab : χ a b = -1) (j : Bool) {x : Face a b}
    (hx : x≠0) (he : down a b f x=0) : wave a b f false j x = 0 := by
  obtain ⟨k,l⟩ := pair_pos ab hx
  have i := h.2.2 _ k
  have m := h.2.2 _ l
  unfold down at he
  simp [wave,tag,show f (x:G)=0 by omega,show f ((x:G)+a)=0 by omega]

lemma separating {x y : G} (hx : x≠0) (hxy : x≠y) : ∃ z, χ x z= -1 ∧ χ y z=1 := by
  obtain ⟨z,hz⟩ := away hx
  rcases signs y z with t|t
  · exact ⟨z,hz,t⟩
  obtain ⟨u,hu⟩ := away (show x+y≠0 by simpa)
  rw [cl] at hu
  rcases signs x u with g|g
  · rw [g,one_mul] at hu
    exact ⟨z+u,by rw [cr,hz,g,mul_one],by rw [cr,t,hu];decide⟩
  rw [g] at hu
  exact ⟨u,g,by omega⟩

lemma absent (h : Net 8 1 f) : False := by
  obtain ⟨x,hx,g⟩ := heavy h (by decide)
  have := bound h (by decide) hx
  omega

lemma not_three (h : Net 16 4 f) {u : G} (hu : u ≠ 0) : f u ≠ 3 := by
  intro e
  obtain ⟨v,hv⟩ := away hu
  letI := inside hv
  have s : Net 8 (4-f u) (down u v f) := fold h hv
  rw [e] at s
  exact absent s

lemma norm_zero (h : Net n 0 f) (x : G) : f x=0 := by
  have pos (y : G) : 0≤f y := by
    by_cases a : y=0
    · simp [a,h.2.1]
    exact h.2.2 y a
  have le := single_le_sum (s:=univ) (f:=f) (fun i _ => pos i) (mem_univ x)
  rw [total h,mul_zero] at le
  exact le_antisymm le (pos _)

lemma rank3two (h : Net 8 2 f) : ∃ x, x≠0 ∧ f x=2 := by
  obtain ⟨x,hx,p⟩ := heavy h (by decide)
  exact ⟨x,hx,le_antisymm (bound h (by decide) hx) p⟩

lemma triple_odd {x y : G} (hx : x ≠ 0) (hy : y≠0) (hxy : x≠y)
    (orth : χ x y = 1) {t : ℤ} (h : Net 32 t f) (h0 : f 0 = -6) (h1 : f x=2)
    (h2 : f y=2) (h3 : f (x+y)=0) :
    ∃ z, z≠0 ∧ z≠x ∧ z≠y ∧ z≠x+y ∧ χ x z=1 ∧ χ y z=1 ∧ f z=2 := by
  obtain ⟨b,ab,by'⟩ := separating hx hxy
  have tt := h.2.1
  have tt' : t=6 := by omega
  subst t
  letI := inside ab
  let u : Face x b := ⟨y,orth,(cs _ _).trans by'⟩
  have un : u≠0 := fun z => hy (congrArg Subtype.val z)
  have m : Net 16 (6-f x) (down x b f) := fold h ab
  rw [h1] at m
  have k : down x b f u = 2 := by change f y + f (y+x) = 2; rw [h2,add_comm y,h3,add_zero]
  obtain ⟨v,uv⟩ := away un
  letI := inside uv
  have s : Net 8 (4 - down x b f u) (down u v (down x b f)) := fold m uv
  rw [k] at s
  obtain ⟨z,zn,hz⟩ := rank3two s
  obtain ⟨d,zd⟩ := away zn
  letI := inside zd
  have q : Net 4 (2-down u v (down x b f) z) (down z d (down u v (down x b f))) := fold s zd
  rw [hz] at q
  let X := fun i => wave x b f false i
  let Y := fun i j => wave u v (X i) false j
  have szero (w : Face u v) (hw : w≠0) (e : down u v (down x b f) w=0) (i j : Bool) :
      Y i j w = 0 := by
    obtain ⟨h4,h5⟩ := pair_pos uv hw
    have g := m.2.2 _ h4
    have f' := m.2.2 _ h5
    rw [down] at e
    have t1 := wave_zero h ab i h4 (by omega)
    have t2 := wave_zero h ab i h5 (by omega)
    simp [Y,X,wave,tag] at t1 t2 ⊢
    rw [t1,t2]; ring
  have div (i j : Bool) : 4 ∣ Y i j 0 + Y i j z := by
    let Z := wave z d (Y i j) false false
    have ez (w : Face z d) (hw : w≠0) : Z w = 0 := by
      obtain ⟨h4,h5⟩ := pair_pos zd hw
      have g := s.2.2 _ h4
      have f' := s.2.2 _ h5
      have w0 := norm_zero q w
      rw [down] at w0
      simp only [Z,wave_zz,down]
      rw [szero _ h4 (by omega),szero _ h5 (by omega),add_zero]
    have e1 := interchange (n:=16) h.1 ab false i
    have e2 := interchange (n:=8) e1 uv false j
    have e3 := interchange (n:=4) e2 zd false false 0
    have e : ft Z 0 = Y i j 0 + Y i j z := by
      simp only [ft,zc,one_mul]
      rw [sum_eq_single 0 (fun i _ hi => ez i hi) (by simp)]
      simp [Z,down]
    rw [← e,show ft Z 0 = _ from e3]
    exact dvd_mul_of_dvd_left (by decide : (4:ℤ) ∣ -4) _
  let w : G := ((z : Face x b):G)
  have hn := pair_pos uv zn
  have ha := pair_pos ab hn.1
  have hb := pair_pos ab hn.2
  have wf : w≠0 := ha.1
  have wa : w+x≠0 := ha.2
  have wy : w+y≠0 := hb.1
  have wc : w+y+x≠0 := hb.2
  have we : χ x w=1 := (near (z:Face x b)).1
  have wye : χ y w=1 := (near z).1
  have ev (p : G) (e : p=w ∨ p=w+x ∨ p=w+y ∨ p=w+y+x) (hp : f p=2) :
      ∃ z, z≠0 ∧ z≠x ∧ z≠y ∧ z≠x+y ∧ χ x z=1 ∧ χ y z=1 ∧ f z=2 := by
    have a : p≠0 ∧ p+x≠0 ∧ p+y≠0 ∧ p+y+x≠0 ∧ χ x p=1 ∧ χ y p=1 := by
      rcases e with rfl|rfl|rfl|rfl <;>
        simp only [cr,orth,(cs y x).trans orth,diag,one_mul,we,wye,dup',
          show w+x+y=w+y+x by ac_rfl,
          show w+y+x+y=w+x by rw [add_right_comm _ x y,dup'],
          wf,wa,wy,wc,ne_eq,not_false_eq_true,and_self]
    refine ⟨p,a.1,fun u => a.2.1 (addz.mpr u),fun u => a.2.2.1 (addz.mpr u),?_,
      a.2.2.2.2.1,a.2.2.2.2.2,hp⟩
    intro u
    apply a.2.2.2.1
    rw [u,dup',two]
  have w1 := h.2.2 _ wf
  have w2 := h.2.2 _ wa
  have w3 := h.2.2 _ wy
  have w4 := h.2.2 _ wc
  change f w + f (w+x) + (f (w+y) + f (w+y+x)) = 2 at hz
  have d1 := div true false
  have d2 := div false true
  simp only [Y,X,wave,tag,SignedChart.val,Bool.false_eq_true,if_false,if_true,add_zero,
    AddSubgroup.coe_zero,zero_add,AddSubgroup.coe_add] at d1 d2
  change 4 ∣ f 0 + -1*f x + 1*(f y + -1*f (y+x)) +
    (f w + -1*f (w+x) + 1*(f (w+y) + -1*f (w+y+x))) at d1
  change 4 ∣ f 0 + 1*f x + -1*(f y + 1*f (y+x)) +
    (f w + 1*f (w+x) + -1*(f (w+y) + 1*f (w+y+x))) at d2
  rw [add_comm x y] at h3
  by_cases e : f w=2
  · exact ev _ (by tauto) e
  by_cases e1 : f (w+x)=2
  · exact ev _ (by tauto) e1
  by_cases e2 : f (w+y)=2
  · exact ev _ (by tauto) e2
  exact ev (w+y+x) (by tauto) (by omega)

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

def Star (f : G → ℤ) := ∃ a b c, a≠0 ∧ b≠0 ∧ a≠b ∧ c≠0 ∧ c≠a ∧ c≠b ∧ c≠a+b ∧
    χ a b=1 ∧ χ a c=1 ∧ χ b c=1 ∧ f a=2 ∧ f b=2 ∧ f c=2 ∧ f (a+b)=0

def Thin (f : G → ℤ) := ∀ x, x≠0 → f x ≤ 1

lemma close (h : Net 32 6 f) (ns : ¬Star f) {x y : G} (hxy : x≠y)
    (h1 : f x=2) (h2 : f y=2) (h3 : χ x y=1) : f (x+y)=2 := by
  have h0 := h.2.1
  have hx : x≠0 := by intro z; rw [z] at h1;omega
  have hy : y≠0 := by intro z; rw [z] at h2;omega
  obtain ⟨b,ab,yb⟩ := separating hx hxy
  letI := inside ab
  let u : Face x b := ⟨y,h3,(cs _ _).trans yb⟩
  have un : u≠0 := fun z => hy (congrArg Subtype.val z)
  have m : Net 16 (6-f x) (down x b f) := fold h ab
  rw [h1,show (6:ℤ)-2=4 by decide] at m
  have le := bound m (by decide) un
  have ne := not_three m un
  have e : down x b f u = 2 + f (x+y) := by
    change f y + f (y+x) = _
    rw [h2,add_comm y]
  have g := h.2.2 (x+y) (by simpa)
  by_contra k
  have e0 : f (x+y)=0 := by omega
  obtain ⟨z,hz,hzx,hzy,v,t,g',l⟩ := triple_odd hx hy hxy h3 h h0 h1 h2 e0
  exact ns ⟨x,y,z,hx,hy,hxy,hz,hzx,hzy,v,h3,t,g',h1,h2,l,e0⟩

def HasStar (f : G → ℤ) := ∃ a b, f a=1 ∧ ∃ ab : χ a b= -1, letI := inside ab; Star (down a b f)

lemma touch_double (h : Net 64 7 f) (lt : Thin f) {a b : G} (ha : f a=1)
    (ab : χ a b= -1) : ∃ y : Face a b, y≠0 ∧ down a b f y=2 := by
  letI := inside ab
  have m : Net 32 (7-f a) (down a b f) := fold h ab
  rw [ha,show (7:ℤ)-1=6 by decide] at m
  by_contra! v
  have e (y : Face a b) : down a b f y ^ 2 = down a b f y + if y=0 then 42 else 0 := by
    by_cases r : y=0
    · rw [r,m.2.1,if_pos rfl];norm_num
    rw [if_neg r]
    have i := down_thin h lt ab _ r
    have j := m.2.2 y r
    have k := v y r
    rcases show down a b f y=0 ∨ down a b f y=1 from by omega with u|u <;> rw [u] <;> norm_num
  have q := odd_norm (k:=5) (by decide) (by decide) m (by decide)
  simp only [e,sum_add_distrib,total m,sum_ite_eq',mem_univ,if_true] at q
  norm_num at q

lemma down_eq (h : Net 64 7 f) (lt : Thin f) {a b : G} (ha : f a=1)
    (ab : χ a b= -1) {x : Face a b} (hx : down a b f x=2) :
    f (x:G)=1 ∧ f ((x:G)+a)=1 := by
  have hn : x≠0 := by intro z; simp [z,down,ha,h.2.1] at hx
  obtain ⟨t,u⟩ := pair_pos ab hn
  have p := lt _ t
  have q := lt _ u
  unfold down at hx
  omega

lemma shared (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) {a b c : G}
    (ha : f a=1) (hb : f b=1) (hc : f c=1) (hab : f (b+a)=1) (hac : f (c+a)=1)
    (e1 : χ a b=1) (e2 : χ a c=1) (e3 : χ b c=1)
    (bc : b≠c) (ba : b+a≠c) : f (b+c)=1 ∧ f (b+c+a)=1 := by
  have an : a≠0 := by intro z; simp [z,h.2.1] at ha
  obtain ⟨q,aq⟩ := away an
  letI := inside aq
  have flip (u : G) (e : χ a u=1) (f1 : f u=1) (f2 : f (u+a)=1) :
      ∃ x : Face a q, down a q f x=2 ∧ ((x:G)=u ∨ (x:G)=u+a) := by
    rcases signs q u with v|v
    · exact ⟨⟨u,e,v⟩,show f u+ f (u+a)=2 by rw [f1,f2]; decide,Or.inl rfl⟩
    exact ⟨⟨u+a,by rw [cr,e,diag,mul_one],by rw [cr,v,cs q a,aq];decide⟩,
      show f (u+a)+f (u+a+a)=2 by rw [f2,dup',f1];decide,Or.inr rfl⟩
  obtain ⟨x,hx,xb⟩ := flip b e1 hb hab
  obtain ⟨y,hy,yc⟩ := flip c e2 hc hac
  have xne : x≠y := by
    intro e
    have q : (x:G)=(y:G) := congrArg Subtype.val e
    rcases xb with d|d <;> rcases yc with t|t <;> rw [d,t] at q
    · exact bc q
    · exact ba (by rw [q,dup'])
    · exact ba q
    · exact bc (add_right_cancel q)
  have orth : χ x y=1 := by
    change χ (x:G) (y:G)=1
    rcases xb with d|d <;> rcases yc with t|t <;> simp [d,t,cl,cr,e1,e2,e3,(cs b a).trans e1]
  have m : Net 32 (7-f a) (down a q f) := fold h aq
  rw [ha] at m
  have nst : ¬ Star (down a q f) := fun s => ns ⟨a,q,ha,aq,s⟩
  have p := down_eq h lt ha aq (close m nst xne hx hy orth)
  change f ((x:G)+(y:G))=1 ∧ f ((x:G)+(y:G)+a)=1 at p
  rcases xb with d|d <;> rcases yc with t|t <;> rw [d,t] at p
  · exact p
  · rw [← add_assoc,dup'] at p; exact p.symm
  · rw [add_right_comm b a c,dup'] at p; exact p.symm
  · rw [add_add_add_comm,two,add_zero] at p; exact p

lemma diffs (h : Net 64 7 f) {a b : G} (ha : f a=1) (hab : f (b+a)=1) : a≠0 ∧ b≠a := by
  have h0 := h.2.1
  constructor
  · rintro rfl;omega
  · rintro rfl;rw [two] at hab;omega

end
end ProbeSpace

open ProbeSpace in
theorem flat_binary_residue_close {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}
    (h : Net 32 6 f) (ns : ¬Star f) {x y : G} (hxy : x≠y)
    (h1 : f x=2) (h2 : f y=2) (h3 : χ x y=1) : f (x+y)=2 := by
  exact close h ns hxy h1 h2 h3

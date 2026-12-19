import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.TreePartitionBoundaryProjection
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticFourBitBoundaryTransfer
import AFTD.Kb.Tcs.QuarticTwoPlaneGluing
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_rank_four_cut_mass

Topic: graphs   Node: 72a41f2106c9

Provenance: helper lemma. OP-3798, derived here by splitting the six edges into two triples. Compare the edge-pair parity theorem https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 and the earlier three-deletion congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ .

Let C be a self-dual binary additive code with the sites partitioned by maps a and b whose disjoint union is a bijection, each side having at least three sites. Suppose a surjective linear map f from words to two symplectic planes realizes the sum of local determinants on the a side as the symplectic product on those planes. For a site i on the a side, the number of ordered compatible pairs with both words zero at a(i), modulo four, equals the sum of the three counts of compatible pairs where the two first-plane images both lie on a given line of the first plane. Compatibility is vanishing of all local determinants.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4200
namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I J K V : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    [DecidableEq I] [DecidableEq J] [Fintype V] [AddCommGroup V] [Module F V]
    (C : Code K V) (a : I → K) (b : J → K) (f : V →ₗ[F] W)

def proj : V →ₗ[F] (I ⊕ Bool → P) where
  toFun := fun v => Sum.elim (fun i => C.X v (a i)) (fun j => if j then (f v).2 else (f v).1)
  map_add' := by
    intro x y;funext j
    rcases j with j|(_|_) <;> simp [C.ad]
  map_smul' := by
    intro r x
    rcases (by decide : ∀ c:F,c=0 ∨ c=1) r with rfl|rfl <;>
      funext j <;> rcases j with j|(_|_) <;> simp [c0]

abbrev Side := LinearMap.range (proj C a f)
def side (x : V) : Side C a f := ⟨proj C a f x,x,rfl⟩
def ends (x : Side C a f) : W := (x.val (.inr false),x.val (.inr true))
lemma end_side (x : V) : ends C a f (side C a f x)=f x := rfl

def SideIso : Prop := ∀ x y,
    (∑ i,det (C.X x (a i)) (C.X y (a i)))=om (f x) (f y)

lemma isoSide (h : SideIso C a f) (x y : Side C a f) : form x.val y.val=0 := by
  obtain ⟨x,⟨u,rfl⟩⟩ := x
  obtain ⟨y,⟨v,rfl⟩⟩ := y
  rw [form,Fintype.sum_sum_type,Fintype.sum_bool,add_comm (det _ _ : F)]
  exact (congrArg (fun t=>t+om (f u) (f v)) (h u v)).trans (dbl _)

lemma sideBound (h : SideIso C a f) :
    Fintype.card (Side C a f)≤2^Fintype.card (I ⊕ Bool) := by
  let T := univ.filter fun q : I ⊕ Bool → P => ∀ y : Side C a f, form q y.val=0
  have s : (univ.image (fun y : Side C a f=>y.val)) ⊆ T := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨mem_univ _,isoSide C a f h x⟩
  let N := ∑ q : I ⊕ Bool → P, ∑ y : Side C a f, Q3798Fourier.sign (form q y.val)
  have c : N=(T.card:ℤ)*Fintype.card (Side C a f) := by
    have t (q : I ⊕ Bool → P) : (∑ y : Side C a f, Q3798Fourier.sign (form q y.val)) =
        if ∀ y : Side C a f, form q y.val=0 then (Fintype.card (Side C a f):ℤ) else 0 := by
      apply Q3798Fourier.ortho
      intro x y
      simp only [form,Submodule.coe_add,Pi.add_apply,det_add,sum_add_distrib]
    unfold N T
    simp_rw [t]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  have d : N=(4:ℤ)^Fintype.card (I ⊕ Bool) := by
    unfold N
    rw [sum_comm]
    simp_rw [all_sum]
    rw [sum_eq_single (0:Side C a f)]
    · simp
    · intro y _ ne;exact if_neg fun e=>ne (Subtype.ext e)
    simp
  have r := card_le_card s
  rw [card_image_of_injective _ Subtype.val_injective,card_univ] at r
  have k : T.card*Fintype.card (Side C a f)=
      (2^Fintype.card (I ⊕ Bool))*(2^Fintype.card (I ⊕ Bool)) := by
    rw [←mul_pow,show (2:ℕ)*2=4 by rfl]
    exact_mod_cast c.symm.trans d
  by_contra! v
  have x := Nat.mul_lt_mul_of_lt_of_lt (v.trans_le r) v
  exact (Nat.ne_of_lt x) k.symm

def cover (a : I → K) (b : J → K) := Function.Bijective (Sum.elim a b)
lemma sidePair (ab : cover a b) (ha : SideIso C a f) (hb : SideIso C b f)
    (onto : Function.Surjective f) :
    Fintype.card (Side C a f)=2^Fintype.card (I ⊕ Bool) ∧
    Fintype.card (Side C b f)=2^Fintype.card (J ⊕ Bool) ∧
    (∀ x y, side C a f x=side C a f y → side C b f x=side C b f y → x=y) ∧
    (∀ x y, ends C a f x=ends C b f y → ∃ z,side C a f z=x ∧ side C b f z=y) := by
  choose g hg using onto
  have sec (w : W) : f (g w+g 0)=w := by rw [map_add,hg,hg,add_zero]
  let h := fun u : V×W => (side C a f u.1,side C b f (u.1+(g u.2+g 0)))
  have hinj (x y) (p : side C a f x=side C a f y) (q : side C b f x=side C b f y) :
      x=y := by
    apply C.inj
    funext k
    obtain ⟨i,rfl⟩ := ab.2 k
    cases i with
    | inl i => exact congrFun (congrArg Subtype.val p) (.inl i)
    | inr i => exact congrFun (congrArg Subtype.val q) (.inl i)
  have e (u : V×W) : ends C a f (h u).1+ends C b f (h u).2=u.2 := by
    change f u.1+f (u.1+(g u.2+g 0))=u.2
    rw [map_add,sec,←add_assoc,dbl,zero_add]
  have inj : Function.Injective h := by
    rintro ⟨x,w⟩ ⟨y,z⟩ eq
    have u : w=z := (e (x,w)).symm.trans (eq ▸ e (y,z))
    subst z
    have q : proj C b f (x+(g w+g 0))=proj C b f (y+(g w+g 0)) :=
      congrArg Subtype.val (congrArg Prod.snd eq)
    simp only [map_add] at q
    exact Prod.ext (hinj x y (congrArg Prod.fst eq) (Subtype.ext (add_right_cancel q))) rfl
  have ck : Fintype.card K=Fintype.card I+Fintype.card J := by
    rw [←Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.ofBijective _ ab)).symm
  have cw : Fintype.card (V×W)=(2^Fintype.card (I ⊕ Bool))*(2^Fintype.card (J ⊕ Bool)) := by
    rw [Fintype.card_prod,C.size,ck,show Fintype.card W=2^4 by decide,
      Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,←pow_add,←pow_add]
    congr 1;omega
  have le := Fintype.card_le_of_injective _ inj
  rw [cw,Fintype.card_prod] at le
  have p := sideBound C a f ha
  have q := sideBound C b f hb
  have aeq : Fintype.card (Side C a f)=2^Fintype.card (I ⊕ Bool) := by
    apply le_antisymm p
    exact Nat.le_of_mul_le_mul_right (le.trans (Nat.mul_le_mul_left _ q)) (by positivity)
  have beq : Fintype.card (Side C b f)=2^Fintype.card (J ⊕ Bool) := by
    apply le_antisymm q
    exact Nat.le_of_mul_le_mul_left (le.trans (Nat.mul_le_mul_right _ p)) (by positivity)
  refine ⟨aeq,beq,hinj,?_⟩
  have sur := ((Fintype.bijective_iff_injective_and_card h).mpr
    ⟨inj,by rw [cw,Fintype.card_prod,aeq,beq]⟩).2
  intro x y k
  obtain ⟨⟨v,w⟩,r⟩ := sur (x,y)
  have z := e (v,w)
  rw [r] at z
  change ends C a f x+ends C b f y=w at z
  rw [k,dbl] at z
  subst w
  refine ⟨v,congrArg Prod.fst r,?_⟩
  have t : side C b f (v+(g 0+g 0))=y := congrArg Prod.snd r
  rwa [dbl,add_zero] at t

def piece (h : SideIso C a f) (size : Fintype.card (Side C a f)=2^Fintype.card (I ⊕ Bool)) :
    Code (I ⊕ Bool) (Side C a f) where
  X := fun x=>x.val
  ad := fun _ _=>rfl
  inj := Subtype.val_injective
  size := size
  iso := isoSide C a f h

end
end Q3798Join


namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

variable {I J K V L R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    [Fintype V] [AddCommGroup V] [Module F V]
    [Fintype L] [AddCommGroup L] [Module F L] [Fintype R] [AddCommGroup R] [Module F R]
    (C : Code K V) (A : Code (I ⊕ Bool) L) (B : Code (J ⊕ Bool) R)

def count (C : Code K V) (p : V → Prop) : D :=
  ∑ x, ∑ y, if p x ∧ p y ∧ compat (C.X x) (C.X y) then 1 else 0

lemma glueTab (left : V → L) (right : V → R)
    (inj : ∀ x y,left x=left y → right x=right y → x=y)
    (sur : ∀ x y,bdry A x=bdry B y → ∃ z,left z=x ∧ right z=y)
    (agree : ∀ x,bdry A (left x)=bdry B (right x))
    (com : ∀ x y, compat (C.X x) (C.X y) ↔
      compat (inner A (left x)) (inner A (left y)) ∧ compat (inner B (right x)) (inner B (right y)))
    (f : L → P) :
    join (tab A f) (raw B)=count C (fun x=>f (left x)=0) := by
  let U := fun x y : L => compat (inner A x) (inner A y) ∧ f x=0 ∧ f y=0
  let v := fun (x : L×L) (y : R×R) =>
    bdry A x.1=bdry B y.1 ∧ bdry A x.2=bdry B y.2
  let g := fun (x : L×L) (y : R×R) =>
    if U x.1 x.2 ∧ compat (inner B y.1) (inner B y.2) then (1:D) else 0
  have e : join (tab A f) (raw B)=∑ x:L×L,∑ y:R×R, if v x y then g x y else 0 := by
    rw [tab_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases h : U x y
    · rw [if_pos h]
      refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
      simp only [g,h,true_and,v,and_true]
      simp [ite_and,eq_comm]
    rw [if_neg h]
    simp [g,h]
  rw [e,←Fintype.sum_prod_type',←sum_filter,count,←Fintype.sum_prod_type']
  symm
  apply sum_bij (fun p _=>((left p.1,left p.2),(right p.1,right p.2)))
  · exact fun x _=>mem_filter.mpr ⟨mem_univ _,agree _,agree _⟩
  · intro x _ y _ t
    have p := congrArg Prod.fst t
    have q := congrArg Prod.snd t
    exact Prod.ext (inj _ _ (congrArg Prod.fst p) (congrArg Prod.fst q))
      (inj _ _ (congrArg Prod.snd p) (congrArg Prod.snd q))
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ h
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    obtain ⟨p,i,j⟩ := sur x z a
    obtain ⟨q,k,l⟩ := sur y w b
    exact ⟨(p,q),mem_univ _,by simp [i,j,k,l]⟩
  · intro x _
    simp only [g,U,com]
    apply if_congr _ rfl rfl;tauto

lemma lineSum_tab :
    lineSum (raw A) =
      tab A (fun x=>((bdry A x).1.1,0))+
      tab A (fun x=>((bdry A x).1.2,0))+
      tab A (fun x=>((bdry A x).1.1+(bdry A x).1.2,0)) := by
  funext s t
  simp only [lineSum,raw,tab,Pi.add_apply,←sum_add_distrib]
  have w (p : Prop) [Decidable p] (f : L→L→D) :
      (if p then ∑ x,∑ y,f x y else 0)=∑ x,∑ y,if p then f x y else 0 := by by_cases h:p <;> simp [h]
  simp only [w,←sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases a : bdry A x=s
  · by_cases b : bdry A y=t
    · have h (x y:F) : x+y=0 ↔ x=y := by decide +revert
      simp only [a,b,Prod.mk_eq_zero, h,true_and,and_true]
      split_ifs <;> first | rfl | tauto
    simp [b]
  simp [a]

end
end Q3798Join

open Q3798Fourier Q3798Plane Q3798Join in
theorem quartic_rank_four_cut_mass {I J K V : Type}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    [DecidableEq I] [DecidableEq J] [Fintype V] [AddCommGroup V] [Module F V]
    (C : Code K V) (a : I → K) (b : J → K) (f : V →ₗ[F] W)
    (n : 3≤Fintype.card I) (m : 3≤Fintype.card J)
    (ab : Function.Bijective (Sum.elim a b)) (ha : SideIso C a f)
    (onto : Function.Surjective f) (i : I) :
    mass C (a i) = Q3798Join.count C (fun x=>(f x).1.1=0) +
      Q3798Join.count C (fun x=>(f x).1.2=0) +
      Q3798Join.count C (fun x=>(f x).1.1=(f x).1.2) := by
  classical
  have hb : SideIso C b f := by
    intro x y
    have t := C.iso x y
    unfold form at t
    rw [←Equiv.sum_comp (Equiv.ofBijective _ ab),Fintype.sum_sum_type] at t
    change (∑ i,det (C.X x (a i)) (C.X y (a i)))+
      (∑ j,det (C.X x (b j)) (C.X y (b j)))=0 at t
    rw [ha] at t
    exact add_left_cancel (t.trans (dbl _).symm)
  obtain ⟨l,r,inj,sur⟩ := sidePair C a b f ab ha hb onto
  let A := piece C a f ha l
  let B := piece C b f hb r
  let left := side C a f
  let right := side C b f
  have cmp (x y) : compat (C.X x) (C.X y) ↔
      compat (inner A (left x)) (inner A (left y)) ∧ compat (inner B (right x)) (inner B (right y)) := by
    refine ⟨fun h=>⟨fun i=>h (a i),fun j=>h (b j)⟩,?_⟩
    intro h k
    obtain ⟨p,rfl⟩ := ab.2 k
    cases p with
    | inl i => exact h.1 i
    | inr j => exact h.2 j
  have tr := glueTab C A B left right inj sur (fun x=>rfl) cmp
  have g := quartic_two_plane_gluing A B n m i
  have t : join (rooted A i) (raw B)=mass C (a i) := by
    rw [rooted,tr]
    unfold Q3798Join.count mass bucket
    refine Finset.sum_congr rfl fun x _=>?_
    have eq (y : V) : inner A (left y) i=C.X y (a i) := rfl
    by_cases h : C.X x (a i)=0 <;> simp [eq,h]
  rw [t,lineSum_tab] at g
  have add (p q : Table) : join (p+q) (raw B)=join p (raw B)+join q (raw B) := by
    simp [join,add_mul,Finset.sum_add_distrib]
  rw [add,add,tr,tr,tr] at g
  have z (x : V) : bdry A (left x)=f x := rfl
  have h : ∀ x y:F, x+y=0 ↔ x=y := by decide
  simpa only [z,Prod.mk_eq_zero,h,and_true] using g

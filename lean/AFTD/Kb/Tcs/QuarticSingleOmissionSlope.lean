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
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G

/-!
# quartic_single_omission_slope

Topic: graphs   Node: 9d1fb6905825

Provenance: helper lemma. OP-3798. Derived here from the parity of one affine fiber with two edge tests. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 on even counts and https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ on the second moment.

Let I be a finite type with decidable equality and G a simple graph on I with decidable adjacency. Suppose G is connected and regular of degree four, with at least five vertices. Let p be an edge and use the binary space pinned G p of even edge sets missing p. For a pinned word z, an omission at vertex i is a pinned x whose projection in coding G reg p hc at i is zero and for which exactly two pinned words y have every local determinant with x zero and the local determinant with z at i zero. Count an omission once for each such i. Let s be any binary linear test on the pinned space and z any pinned word. For nonzero x the tangent, meaning deriv in the boundary slope formula with B the boundary of intersection, the ordinary edge bits and q the two endpoints of an edge, equals s(z) plus the weight parity of z times s(x) when x and its complement are tours, zero otherwise, with s(x) then added for every omission of x for z.
-/

set_option maxHeartbeats 5800000
set_option maxRecDepth 3900
namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def bitAt (e : G.edgeSet) : Test (pinned G p) where
  toFun x := x.val e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def edgeB (e : G.edgeSet) := bd G (enc ({e} : Finset G.edgeSet))
def meetB (x : pinned G p) : pinned G p →ₗ[F] (I → F) where
  toFun y := bd G (x.val*y.val)
  map_add' y z := by change bd G (x.val*(y.val+z.val))=_;rw [mul_add,bd_add]
  map_smul' := by
    intro c y
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) c with rfl|rfl
    · simp; funext i; simp [bd]
    simp

lemma edgeEven (e : G.edgeSet) : balanced (edgeB G e) := bd_sum G _
lemma meetEven (x y : pinned G p) : balanced (meetB G p x y) := bd_sum G _
lemma meetComm (x y : pinned G p) : meetB G p x y=meetB G p y x := congrArg (bd G) (mul_comm _ _)
lemma meetSelf (x : pinned G p) : meetB G p x x=0 := by
  change bd G (x.val*x.val)=0
  rw [show x.val*x.val=x.val by ext e;exact (by decide : ∀ t:F,t*t=t) _,pin_bd]

lemma expansion (x y : pinned G p) :
    meetB G p x y=∑ e, (bitAt G p e y*bitAt G p e x) • edgeB G e := by
  have lit (e : G.edgeSet) (i : I) : edgeB G e i=if i∈e.val then 1 else 0 := by
    simp [edgeB,bd,enc,mem_star]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lit,bitAt,LinearMap.coe_mk,AddHom.coe_mk,
    meetB,bd,Q3798Graph.star,sum_filter,Pi.mul_apply,mul_ite,mul_one,mul_zero]
  apply sum_congr rfl;intro e _;rw [mul_comm]

lemma localMeet (x y : pinned G p) (i : I) :
    meetB G p x y i=det ((coding G reg p hc).X x i) ((coding G reg p hc).X y i) :=
  (local_det G reg x.val y.val (pin_bd G p x) (pin_bd G p y) i).symm

lemma memMeet (x y : pinned G p) :
    meetB G p x y=0 ↔ compat ((coding G reg p hc).X x) ((coding G reg p hc).X y) := by
  rw [funext_iff];simp only [localMeet G reg p hc,compat,Pi.zero_apply]

def small (x : pinned G p) :=
  x≠0 ∧ ∀ y,meetB G p x y=0 ↔ y=0 ∨ y=x

include reg hc in
lemma two (n : 5≤Fintype.card I) (x : pinned G p) :
    small G p x ↔ dec x.val∈parts G tour := by
  let C := coding G reg p hc
  constructor
  · rintro ⟨d,u⟩
    have e : (univ.filter fun y=>compat (C.X x) (C.X y))={x,0} := by
      ext;simp [C,←memMeet G reg p hc,u,or_comm]
    apply parts_of_two G reg p hc n x d
    rw [sum_boole,Nat.cast_id,e,card_pair d]
  intro t
  have h := (good_parts G reg p hc x).mpr t
  have d : x≠0 := by
    haveI : Nonempty I := hc.nonempty
    intro e;subst x
    exact h.1 (Classical.arbitrary I) (congrFun (c0 C) _)
  have a : ({x,0} : Finset _) ⊆ univ.filter fun y=>compat (C.X x) (C.X y) := by
    intro y hy
    rw [mem_filter_univ]
    apply (memMeet G reg p hc x y).mp
    rcases mem_insert.mp hy with rfl|q
    · exact meetSelf _ _ _
    rw [mem_singleton.mp q,map_zero]
  have b := h.2
  rw [sum_boole,Nat.cast_id] at b
  have k := eq_of_subset_of_card_le a (by rw [card_pair d];exact b.le)
  refine ⟨d,fun y=>?_⟩
  rw [memMeet G reg p hc]
  change compat (C.X x) (C.X y) ↔ _
  rw [←mem_filter_univ (p:=fun z=>compat (C.X x) (C.X z)) y,←k]
  simp [or_comm]

include reg hc in
lemma nontriv (x : pinned G p) : ∃ t,t≠0 ∧ meetB G p x t=0 := by
  by_cases a : x=0
  · subst x
    have h : 1<Fintype.card (pinned G p) := by
      rw [order G reg p hc]
      haveI : Nonempty I := hc.nonempty
      exact one_lt_pow₀ (by decide) Fintype.card_pos.ne'
    haveI : Nontrivial (pinned G p) := Fintype.one_lt_card_iff_nontrivial.mp h
    obtain ⟨t,d⟩ := exists_ne (0:pinned G p)
    exact ⟨t,d,by rw [meetComm,map_zero]⟩
  exact ⟨x,a,meetSelf _ _ _⟩

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

include reg hc in
lemma independent (n : 5≤Fintype.card I) (x : pinned G p) (d : ¬small G p x) :
    ∃ a,meetB G p x a=0 ∧ a≠0 ∧ a≠x := by
  by_cases b : x=0
  · subst x
    obtain ⟨t,nt,ht⟩ := nontriv G reg p hc 0
    exact ⟨t,ht,nt,nt⟩
  by_contra! bad
  apply d
  refine ⟨b,fun a=>⟨fun h=>or_iff_not_imp_left.mpr (bad a h),?_⟩⟩
  rintro (rfl|rfl)
  · rw [map_zero]
  exact meetSelf _ _ _

include reg hc in
lemma wgraph (n : 5≤Fintype.card I) (s : Test (pinned G p)) (x : pinned G p) :
    weight (meetB G p) s x=if dec x.val∈parts G tour then s x else 0 := by
  unfold weight
  simp only [←two G reg p hc n]
  by_cases h : small G p x
  · have e : (univ.filter fun y=>meetB G p x y=0)={x,0} := by ext y;simp [h.2,or_comm]
    rw [if_pos h,←sum_filter,e,sum_pair h.1,map_zero,add_zero]
  rw [if_neg h]
  have step (a : pinned G p) (ha : meetB G p x a=0) (da : a≠0) (ea : s a=0) :
      (∑ y,if meetB G p x y=0 then s y else 0)=0 := by
    apply pair_off _ da
    intro y;rw [map_add,map_add,ha,ea,add_zero,add_zero]
  obtain ⟨a,ha,da,na⟩ := independent G reg p hc n x h
  by_cases b : x=0
  · subst x
    have q : ¬Function.Injective s := by
      intro inj
      have p1 := Fintype.card_le_of_injective _ inj
      rw [order G reg p hc,show Fintype.card F=2 from ZMod.card 2] at p1
      exact (not_lt_of_ge p1) (lt_of_le_of_lt (by decide : 2≤2^1) (Nat.pow_lt_pow_right (by decide) (by omega)))
    rw [Function.Injective] at q
    push Not at q
    obtain ⟨u,v,e,d⟩ := q
    exact step (u+v) (by rw [meetComm,map_zero])
      (fun h=>d (add_right_cancel (h.trans (dbl v).symm))) (by rw [map_add,e,dbl])
  by_cases t : s a=0
  · exact step a ha da t
  by_cases u : s x=0
  · exact step x (meetSelf _ _ _) b u
  exact step (a+x) (by rw [map_add,ha,meetSelf,add_zero])
    (fun h=>na (add_right_cancel (h.trans (dbl x).symm)))
    (by rw [map_add];exact (by decide : ∀ i j:F,i≠0→j≠0→i+j=0) _ _ t u)

include reg hc in
lemma image_all (x : pinned G p) (sm : small G p x) (r : I → F) (a : balanced r) :
    ∃ y,meetB G p x y=r := by
  obtain ⟨e,he⟩ : ∃ e,x.val e≠0 := by
    by_contra! k
    exact sm.1 (Subtype.ext (funext k))
  obtain ⟨i⟩ := hc.nonempty
  let T := fun y : pinned G p => (fun j : Out i=>meetB G p x y j.val,y.val e)
  have inj : Function.Injective T := by
    intro y z w
    have d := congrArg Prod.snd w
    change y.val e=z.val e at d
    have k : ∀ j,j≠i → meetB G p x (y+z) j=0 := by
      intro j hj
      rw [map_add,Pi.add_apply]
      exact (congrArg (fun u=>u+meetB G p x z j)
        (congrFun (congrArg Prod.fst w) (⟨j,hj⟩ : Out i))).trans (dbl _)
    have u : meetB G p x (y+z)=0 := by
      have t := meetEven G p x (y+z)
      unfold balanced at t
      rw [sum_eq_single i (fun j _ ne=>k j ne) (by simp)] at t
      ext j
      by_cases h : j=i
      · subst j;exact t
      exact k j h
    rcases (sm.2 _).mp u with r|r
    · exact add_right_cancel (r.trans (dbl _).symm)
    apply False.elim;apply he;rw [←r]
    change y.val e+z.val e=0
    rw [d,dbl]
  have card : Fintype.card (pinned G p)=Fintype.card ((Out i → F) × F) := by
    rw [order G reg p hc,Fintype.card_prod,Fintype.card_fun,noVertex,
      show Fintype.card F=2 from ZMod.card 2,←pow_succ,Nat.sub_add_cancel]
    haveI : Nonempty I := hc.nonempty
    exact Fintype.card_pos
  obtain ⟨y,hy⟩ := ((Fintype.bijective_iff_injective_and_card T).mpr ⟨inj,card⟩).2
    (fun j : Out i=>r j.val,0)
  have oth (j : I) (ne : j≠i) : meetB G p x y j=r j :=
    congrFun (congrArg Prod.fst hy) ⟨j,ne⟩
  have t := balAdd (meetEven G p x y) a
  unfold balanced at t
  rw [sum_eq_single i (fun j _ ne=>by rw [Pi.add_apply,oth j ne,dbl]) (by simp),
    Pi.add_apply] at t
  refine ⟨y,funext fun j=>?_⟩
  by_cases h : j=i
  · subst j;exact add_right_cancel (t.trans (dbl _).symm)
  exact oth j h

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def wt (z : pinned G p) : F := ∑ e,z.val e
def tangent (s : Test (pinned G p)) (z x : pinned G p) : F :=
  deriv (meetB G p) (edgeB G) (bitAt G p) s z x

lemma sqmul (x : G.edgeSet → F) : x*x=x := by
  ext;exact (by decide : ∀ a:F,a*a=a) _

lemma column (x : pinned G p) (sm : small G p x) (e : G.edgeSet) (ep : e≠p)
    (y : pinned G p) (hy : meetB G p x y=edgeB G e) :
    ∃ t : pinned G p, meetB G p x t=edgeB G e ∧ t.val e=1 ∧
      (x.val e=1 → x.val*t.val=enc ({e}:Finset G.edgeSet)) := by
  let a := enc ({e}:Finset G.edgeSet)
  have ae : a e=1 := by simp [a,enc]
  have ap : a p=0 := by simp [a,enc,Ne.symm ep]
  change bd G (x.val*y.val)=bd G a at hy
  let w := x.val*y.val+a
  have bw : bd G w=0 := by rw [show w=_ from rfl,bd_add,hy,dbl]
  have pw : w p=0 := by simp [w,pin_bit,ap]
  have lit : x.val*a=x.val e • a := by
    ext j
    by_cases d : j=e
    · subst j;rfl
    simp [a,enc,d]
  rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x.val e) with b|b
  · have t : x.val*(y.val+w)=0 := by
      simp only [w,mul_add,←mul_assoc,sqmul,lit,b,zero_smul,add_zero,dbl]
    let u : pinned G p := ⟨y.val+w,by rw [bd_add,pin_bd,bw,add_zero],by simp [pw,pin_bit]⟩
    have k : meetB G p x u=0 := by change bd G (x.val*(y.val+w))=0;rw [t];funext i;simp [bd]
    have h : u=0 := by
      rcases (sm.2 u).mp k with r|r
      · exact r
      change x.val*u.val=0 at t
      rw [r,sqmul] at t
      exact r.trans (Subtype.ext t)
    have e0 : y.val e+1=0 := by
      simpa [u,w,b,ae] using congrArg (fun z : pinned G p=>z.val e) h
    exact ⟨y,hy,add_right_cancel (e0.trans (dbl _).symm),fun e=>False.elim (zero_ne_one (b.symm.trans e))⟩
  let u : pinned G p := ⟨w,bw,pw⟩
  have t : x.val*w=w := by simp only [w,mul_add,←mul_assoc,sqmul,lit,b,one_smul]
  have k : meetB G p x u=0 := by change bd G (x.val*w)=0;rw [t,bw]
  have g : x.val*(y+u).val=a := by
    change x.val*(y.val+w)=a
    rw [mul_add,t];unfold w;rw [←add_assoc,dbl,zero_add]
  refine ⟨y+u,?_,?_,fun _=>g⟩
  · change bd G (x.val*(y+u).val)=bd G a;rw [g]
  simpa [b,ae] using congrFun g e

include reg hc in
lemma atGood (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (h : dec x.val∈parts G tour) :
    tangent G p s z x=s z+wt G p z*s x := by
  have sm := (two G reg p hc n x).mpr h
  have sol (e : G.edgeSet) : ∃ t : pinned G p, e≠p → meetB G p x t=edgeB G e ∧
      t.val e=1 ∧ (x.val e=1 → x.val*t.val=enc ({e}:Finset G.edgeSet)) := by
    by_cases ep : e=p
    · exact ⟨0,fun d=>False.elim (d ep)⟩
    obtain ⟨y,hy⟩ := image_all G reg p hc x sm _ (edgeEven G e)
    obtain ⟨t,ht⟩ := column G p x sm e ep y hy
    exact ⟨t,fun _=>ht⟩
  choose u hu using sol
  let Y := ∑ e,(z.val e*x.val e) • u e
  have agree (j : G.edgeSet) (a : x.val j=1) : Y.val j=z.val j := by
    change bitAt G p j Y=z.val j
    unfold Y
    rw [map_sum,sum_eq_single j]
    · have jp : j≠p := by intro e;subst j;rw [pin_bit] at a;exact zero_ne_one a
      rw [map_smul,smul_eq_mul,show bitAt G p j (u j)=1 from (hu j jp).2.1,a,mul_one,mul_one]
    · intro e _ d
      rw [map_smul,smul_eq_mul]
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x.val e) with b|b
      · simp [b]
      have ep : e≠p := by intro i;subst e;rw [pin_bit] at b;exact zero_ne_one b
      have l := congrFun ((hu e ep).2.2 b) j
      have w : bitAt G p j (u e)=0 := by simpa [bitAt,a,enc,Ne.symm d] using l
      rw [w,mul_zero]
    simp
  have v : x.val*Y.val=x.val*z.val := by
    ext j
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x.val j) with b|b
    · simp [b]
    rw [Pi.mul_apply,Pi.mul_apply,agree j b]
  have yz : Y=z := by
    have a : meetB G p x (Y+z)=0 := by
      rw [map_add,show meetB G p x Y=meetB G p x z from congrArg (bd G) v,dbl]
    rcases (sm.2 _).mp a with k|k
    · exact add_right_cancel (k.trans (dbl _).symm)
    have u : x.val*x.val=0 := by
      conv => lhs;rhs;rw [←k]
      change x.val*(Y.val+z.val)=0
      rw [mul_add,v,dbl]
    rw [sqmul] at u
    exact False.elim (sm.1 (Subtype.ext u))
  rw [←show s Y=s z by rw [yz]]
  unfold tangent deriv Y wt
  rw [map_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun e _=>?_
  rw [map_smul,smul_eq_mul]
  by_cases ep : e=p
  · subst e;simp [bitAt,pin_bit]
  rw [←(hu e ep).1,shifted _ _ _ _ (nontriv G reg p hc x)]
  change z.val e * (s (u e)*weight (meetB G p) (bitAt G p e) x +
    (u e).val e*weight (meetB G p) s x)=_
  rw [wgraph G reg p hc n,wgraph G reg p hc n,if_pos h,if_pos h,(hu e ep).2.1,
    show bitAt G p e x=x.val e from rfl]
  ring

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def direction (s : Test (pinned G p)) (x : pinned G p) : pinned G p :=
  ∑ y,if meetB G p x y=0 then s y • y else 0

lemma dir_kernel (s : Test (pinned G p)) (x : pinned G p) :
    meetB G p x (direction G p s x)=0 := by
  unfold direction
  rw [map_sum]
  refine sum_eq_zero fun y _=>?_
  split
  · next h => rw [map_smul,h,smul_zero]
  rw [map_zero]

lemma dir_entry (s : Test (pinned G p)) (x : pinned G p) (e : G.edgeSet) :
    bitAt G p e (direction G p s x)=fiber (meetB G p x) s (bitAt G p e) 0 := by
  unfold direction fiber
  rw [map_sum]
  refine sum_congr rfl fun y _=>?_
  split
  · rw [map_smul,smul_eq_mul]
  rw [map_zero]

include reg hc in
lemma atSingular (s : Test (pinned G p)) (z x : pinned G p)
    (l : (I → F) →ₗ[F] F) (ann : ∀ y,l (meetB G p x y)=0)
    (nt : ∃ t,balanced t ∧ l t=1) :
    tangent G p s z x=l (meetB G p (direction G p s x) z) := by
  haveI : Nonempty I := hc.nonempty
  unfold tangent deriv
  rw [expansion G p (direction G p s x),map_sum]
  refine sum_congr rfl fun e _=>?_
  rw [slope_support _ _ _ (order G reg p hc) (meetEven G p x) l ann nt _ (edgeEven G e),
    map_smul,smul_eq_mul,dir_entry]
  ring

def dot (d : I → F) : (I → F) →ₗ[F] F where
  toFun r := ∑ i,d i*r i
  map_add' := by intros;simp [mul_add,sum_add_distrib]
  map_smul' := by intro a r;simp [mul_sum,mul_left_comm]

def diff (i j : I) : I → F := fun k=>(if k=i then 1 else 0)+(if k=j then 1 else 0)
lemma balDiff (i j : I) : balanced (diff i j) := by
  simp [balanced,diff,sum_add_distrib,dbl]
lemma dotDiff (d : I → F) (i j : I) : dot d (diff i j)=d i+d j := by
  simp [dot,diff,mul_add,sum_add_distrib]

lemma sep {d : I → F} (i j : I) (hi : d i=0) (hj : d j=1) :
    ∃ t,balanced t ∧ dot d t=1 := by
  exact ⟨_,balDiff i j,by rw [dotDiff,hi,hj,zero_add]⟩

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

lemma fullWitness (x a : pinned G p) (all : ∀ i,(coding G reg p hc).X x i≠0)
    (ha : meetB G p x a=0) (nz : a≠0) (ne : a≠x) :
    ∃ l : (I → F) →ₗ[F] F,(∀ y,l (meetB G p x y)=0) ∧
      (∃ t,balanced t ∧ l t=1) ∧ (∀ z,l (meetB G p a z)=0) := by
  let C := coding G reg p hc
  have per (i : I) : ∃ b:F,C.X a i=b • C.X x i := by
    have e := (memMeet G reg p hc x a).mp ha i
    exact (by decide : ∀ u v:P,u≠0 → det u v=0 → ∃ b:F,v=b • u) _ _ (all i) e
  choose d hd using per
  have z0 : ∃ i,d i=0 := by
    by_contra! no
    apply ne
    apply C.inj
    funext i
    rw [hd,(by decide : ∀ x:F,x≠0→x=1) _ (no i),one_smul]
  have z1 : ∃ j,d j=1 := by
    by_contra! no
    apply nz
    apply C.inj
    funext i
    rw [hd,(by decide : ∀ x:F,x≠1→x=0) _ (no i),zero_smul,c0]
    rfl
  obtain ⟨i,t⟩ := z0
  obtain ⟨j,w⟩ := z1
  have eq (z u : pinned G p) (k : I)
      (r : ∀ c:F,d k=c → c=1 → C.X u k=C.X a k) :
      d k*meetB G p u z k=meetB G p a z k := by
    rw [localMeet G reg p hc,localMeet G reg p hc]
    change d k*det (C.X u k) (C.X z k)=det (C.X a k) (C.X z k)
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (d k) with h|h
    · rw [h,zero_mul,hd k,h,zero_smul];simp [det]
    rw [h,one_mul,r _ h rfl]
  refine ⟨dot d,?_,sep i j t w,?_⟩
  · intro y
    change (∑ k,d k*meetB G p x y k)=0
    refine Eq.trans (sum_congr rfl ?_) (meetEven G p a y)
    intro k _
    apply eq
    intro c h r;rw [hd,h,r,one_smul]
  intro y
  change (∑ k,d k*meetB G p a y k)=0
  exact (sum_congr rfl fun k _=>eq y a k (fun _ _ _=>rfl)).trans (meetEven G p a y)

lemma atFull (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (all : ∀ i,(coding G reg p hc).X x i≠0) (h : dec x.val∉parts G tour) :
    tangent G p s z x=0 := by
  let k := direction G p s x
  have h' : ¬ small G p x := fun u=>h ((two G reg p hc n x).mp u)
  obtain ⟨a,b,c,d⟩ := independent G reg p hc n x h'
  obtain ⟨l,ann,nt,_⟩ := fullWitness G reg p hc x a all b c d
  by_cases u : k=0
  · rw [atSingular G reg p hc s z x l ann nt]
    change l (meetB G p k z)=0
    rw [u,meetComm,map_zero,map_zero]
  by_cases v : k=x
  · rw [atSingular G reg p hc s z x l ann nt]
    change l (meetB G p k z)=0
    rw [v,ann]
  obtain ⟨m,b1,c1,d1⟩ := fullWitness G reg p hc x k all (dir_kernel G p s x) u v
  exact (atSingular G reg p hc s z x m b1 c1).trans (d1 z)

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

open Q3798Cross Q3798Pins

def atBit (z : pinned G p) (i : I) : Test (pinned G p) where
  toFun y := meetB G p z y i
  map_add' x y := by rw [map_add,Pi.add_apply]
  map_smul' a x := by rw [map_smul,Pi.smul_apply];rfl

def zerosAt (x z : pinned G p) (i : I) :=
  univ.filter fun y=>meetB G p x y=0 ∧ meetB G p z y i=0

lemma asRow (x z : pinned G p) (i : I) :
    let C := coding G reg p hc
    (zerosAt G p x z i).card=row C (atSite C i (C.X z i)) x := by
  intro C
  rw [row,sum_boole,Nat.cast_id]
  congr 1
  ext y
  simp only [zerosAt,mem_filter_univ,memMeet G reg p hc,localMeet G reg p hc z y,
    atSite,C,det_symm ((coding G reg p hc).X z i),and_comm]

lemma rowValue (s : Test (pinned G p)) (x z : pinned G p) (i : I) (nx : x≠0)
    (zero : (coding G reg p hc).X x i=0) :
    (∑ y ∈ zerosAt G p x z i,s y) =
      if (zerosAt G p x z i).card=2 then s x else 0 := by
  let U := zerosAt G p x z i
  have mem (y : pinned G p) : y∈U ↔ meetB G p x y=0 ∧ meetB G p z y i=0 :=
    mem_filter_univ y
  have xx : x∈U := (mem x).mpr ⟨meetSelf G p x,by rw [localMeet G reg p hc,zero];simp [det]⟩
  have incl : ({x,0}:Finset _) ⊆ U := by
    intro y hy
    rcases mem_insert.mp hy with e|e
    · rw [e];exact xx
    rw [mem_singleton.mp e,mem];simp
  by_cases d : U.card=2
  · have e : {x,0}=U := eq_of_subset_of_card_le incl (by rw [d,card_pair nx])
    rw [if_pos d,←show U=zerosAt G p x z i from rfl,←e,sum_pair nx,map_zero,add_zero]
  rw [if_neg d]
  have ns : ¬U⊆{x,0} := fun j=>d ((congrArg Finset.card (Subset.antisymm j incl)).trans (card_pair nx))
  obtain ⟨y,yu,out⟩ := not_subset.mp ns
  simp only [mem_insert,mem_singleton,not_or] at out
  have d0 : ∃ w∈U,w≠0 ∧ s w=0 := by
    by_cases sy : s y=0
    · exact ⟨y,yu,out.2,sy⟩
    by_cases sx : s x=0
    · exact ⟨x,xx,nx,sx⟩
    obtain ⟨a,b⟩ := (mem y).mp yu
    obtain ⟨c,d⟩ := (mem x).mp xx
    exact ⟨y+x,(mem _).mpr (by simp [Pi.add_apply,a,b,c,d]),
      fun e=>out.1 (add_right_cancel (e.trans (dbl x).symm)),
      by rw [map_add];exact (by decide : ∀ u v:F,u≠0→v≠0→u+v=0) _ _ sy sx⟩
  obtain ⟨w,hw,dw,sw⟩ := d0
  obtain ⟨a,b⟩ := (mem w).mp hw
  rw [zerosAt,sum_filter]
  apply pair_off _ dw
  intro t
  simp [a,b,sw]

def atIndex (i : I) : (I → F) →ₗ[F] F := LinearMap.proj i

lemma unitMask (n : 5≤Fintype.card I) (i : I) :
    ∃ t,balanced t ∧ atIndex i t=1 := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,ne⟩ := exists_ne i
  exact ⟨_,balDiff i j,by simp [diff,atIndex,Ne.symm ne]⟩

lemma zeroAnn (x : pinned G p) (i : I) (zero : (coding G reg p hc).X x i=0) (y : pinned G p) :
    atIndex i (meetB G p x y)=0 := by
  change meetB G p x y i=0
  rw [localMeet G reg p hc,zero]
  simp [det]

lemma single (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (nx : x≠0) (i : I) (zero : (coding G reg p hc).X x i=0) :
    tangent G p s z x = if (zerosAt G p x z i).card=2 then s x else 0 := by
  have no : dec x.val∉parts G tour := fun t=>((good_parts G reg p hc x).mpr t).1 i zero
  have w := wgraph G reg p hc n s x
  rw [if_neg no] at w
  rw [atSingular G reg p hc s z x _ (zeroAnn G reg p hc x i zero) (unitMask n i),meetComm]
  change atBit G p z i (direction G p s x)=_
  rw [←rowValue G reg p hc s x z i nx zero,direction,map_sum,zerosAt,sum_filter]
  conv => lhs;rw [← add_zero (∑ _,_),←w]
  rw [weight,←sum_add_distrib]
  refine sum_congr rfl fun y _=>?_
  by_cases e : meetB G p x y=0
  · simp only [e,if_true,true_and,map_smul,smul_eq_mul]
    exact (by decide : ∀ a b:F,a*b+a=if b=0 then a else 0) _ _
  simp [e]

lemma multiple (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (i j : I) (d : i≠j) (u : (coding G reg p hc).X x i=0) (v : (coding G reg p hc).X x j=0) :
    tangent G p s z x=0 := by
  haveI : Nonempty I := hc.nonempty
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k,ik,jk⟩ : ∃ k : I,k≠i ∧ k≠j := by
    by_contra! bad
    have h : (univ:Finset I) ⊆ {i,j} := by
      intro k _;simp only [mem_insert,mem_singleton];exact or_iff_not_imp_left.mpr (bad k)
    have e := card_le_card h
    rw [card_univ,card_pair d] at e
    omega
  unfold tangent deriv
  refine sum_eq_zero fun e _=>?_
  have aux (r : I → F) (a : balanced r) (l : I) (h : (coding G reg p hc).X x l=0) :=
    slope_support _ s (bitAt G p e) (order G reg p hc) (meetEven G p x)
      (atIndex l) (zeroAnn G reg p hc x l h) (unitMask n l) r a
  have t := (aux _ (balDiff i k) i u).symm.trans (aux _ (balDiff i k) j v)
  simp [diff,atIndex,d,Ne.symm d,Ne.symm ik,Ne.symm jk] at t
  rw [aux _ (edgeEven G e) i u,t,mul_zero,mul_zero]

end
end Q3798Fiber


namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

open Q3798Cross Q3798Pins

def atOmission (s : Test (pinned G p)) (z x : pinned G p) (i : I) : F :=
  let C := coding G reg p hc
  if C.X x i=0 ∧ row C (atSite C i (C.X z i)) x=2 then s x else 0

lemma collapse (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (nx : x≠0) :
    tangent G p s z x =
      (if dec x.val∈parts G tour then s z+wt G p z*s x else 0) +
      ∑ i,atOmission G reg p hc s z x i := by
  let C := coding G reg p hc
  have a (i : I) (d : C.X x i=0) : atOmission G reg p hc s z x i=tangent G p s z x := by
    rw [single G reg p hc n s z x nx i d,asRow G reg p hc]
    simp only [atOmission,show (coding G reg p hc).X x i=0 from d,true_and]
  have b (i : I) (d : C.X x i≠0) : atOmission G reg p hc s z x i=0 :=
    if_neg (fun h=>d h.1)
  by_cases all : ∀ i,C.X x i≠0
  · rw [sum_eq_zero (fun i _=>b i (all i)),add_zero]
    split
    · exact atGood G reg p hc n s z x ‹_›
    exact atFull G reg p hc n s z x all ‹_›
  push Not at all
  obtain ⟨i,d⟩ := all
  have h : dec x.val∉parts G tour := fun t=>((good_parts G reg p hc x).mpr t).1 i d
  rw [if_neg h,zero_add,sum_eq_single i]
  · exact (a i d).symm
  · intro j _ ne
    by_cases e : C.X x j=0
    · exact (a j e).trans (multiple G reg p hc n s z x j i ne e d)
    exact b j e
  simp

end
end Q3798Fiber

open Q3798Graph Q3798Fiber in
theorem quartic_single_omission_slope {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z x : pinned G p)
    (nx : x≠0) :
    tangent G p s z x =
      (if dec x.val∈parts G tour then s z+wt G p z*s x else 0) +
      ∑ i,atOmission G reg p hc s z x i := by
  exact collapse G reg p hc n s z x nx

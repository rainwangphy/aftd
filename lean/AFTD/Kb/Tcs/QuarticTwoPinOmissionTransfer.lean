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
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C

/-!
# quartic_two_pin_omission_transfer

Topic: graphs   Node: 558d3dcef71a

Provenance: original. Related work: OP-3798, proposed here from the restricted compatibility counts. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 on pair parity, arXiv:2304.05299 Theorem 5.17 on tree partitions, and the three-edge parity identity in this campaign.

Let I be a finite type with decidable equality and G a simple graph with decidable adjacency on I. Suppose reg is regularity of degree four, p is any edge, hc is connectedness and I has at least five elements. Fix any u from I to the binary plane P, any b in F, and edges j and k of G. Here the code C is defined to be coding G reg p hc, the code of pinned even sets. Define f and g only on pinned G p, by f(x) = x.val j and g(x) = x.val k. Sum over x in pinned G p the weight f(x) g(x) if dec x.val belongs to parts G tour and form (C.X x) u equals b, and zero otherwise. The answer in F is (1+b) times cutTest C at the identically zero restriction and test functions f,g, plus the sum over i in I of pairMass C i (u i) f g. Thus the two-pin count of a prescribed Hamiltonian slice is recovered from restricted compatible-pair counts and words with zero local projection.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Cross
open Q3798Graph Q3798Plane Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
    (C : Code I V)

def cutMass (a f : V → F) := edges C (fun x => a x=0 ∧ f x=0)

def cutTest (a f g : V → F) : F :=
  ↑((edges C (fun x => a x=0)+cutMass C a (fun x => f x+g x)
    - (cutMass C a f + cutMass C a g))/2)

def testBit (f g : V → F) (x : V) : F := f x * g x

lemma exact_cut (a f g : V → F) (ha : ∀ x w,a (x+w)=a x+a w)
    (hf : ∀ x w,f (x+w)=f x+f w) (hg : ∀ x w,g (x+w)=g x+g w) :
    edges C (fun x => a x=0) + cutMass C a (fun x => f x+g x) =
      (cutMass C a f + cutMass C a g) +
      3*(∑ x, if a x=0 ∧ f x≠0 ∧ g x≠0 then row C a x else 0) := by
  let p := fun x => f x+g x
  have hp (x y) : p (x+y)=p x+p y := by unfold p;rw [hf,hg,add_add_add_comm]
  have u := orbit C a f ha hf
  have v := orbit C a g ha hg
  have t := orbit C a p ha hp
  have k : outside C a f + outside C a g = outside C a p +
      2*(∑ x, if a x=0 ∧ f x≠0 ∧ g x≠0 then row C a x else 0) := by
    unfold outside
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (by decide : ∀ c:F,c=0 ∨ c=1) (f x) with i|i <;>
      rcases (by decide : ∀ c:F,c=0 ∨ c=1) (g x) with j|j <;> by_cases ax : a x=0 <;> simp [p,i,j,dbl,two_mul,ax]
  change edges C (fun x => a x=0)+cutMass C a p=_
  unfold cutMass
  omega

lemma cut_sum (a f g : V → F) (ha : ∀ x w,a (x+w)=a x+a w)
    (hf : ∀ x w,f (x+w)=f x+f w) (hg : ∀ x w,g (x+w)=g x+g w) :
    (∑ x, if a x=0 ∧ row C a x=2 then testBit f g x else 0) = cutTest C a f g := by
  let R (x) := if a x=0 ∧ f x≠0 ∧ g x≠0 then row C a x else 0
  let B (x) := if a x=0 ∧ f x≠0 ∧ g x≠0 ∧ row C a x=2 then (1:ℕ) else 0
  have k (x) : (B x:F)=(if a x=0 ∧ row C a x=2 then testBit f g x else 0) := by
    rcases (by decide : ∀ c:F,c=0 ∨ c=1) (f x) with i|i <;>
      rcases (by decide : ∀ c:F,c=0 ∨ c=1) (g x) with j|j <;>
        simp [B,testBit,i,j]
  have r (x) : R x %4 = (2*B x)%4 := by
    by_cases h : a x=0 ∧ f x≠0 ∧ g x≠0
    · have nx : x≠0 := by
        intro q;subst x
        have e := hf 0 0;rw [zero_add,dbl] at e
        exact h.2.1 e
      by_cases b : 4 ∣ row C a x
      · have ne : row C a x≠2 := by omega
        simp [R,B,h,ne,Nat.mod_eq_zero_of_dvd b]
      have d := thin C a ha x nx h.1 b
      simp [R,B,h,d]
    have k : ¬ (a x=0 ∧ f x≠0 ∧ g x≠0 ∧ row C a x=2) :=
      fun t => h ⟨t.1,t.2.1,t.2.2.1⟩
    simp [R,B,h,k]
  have sm : ∀ S : Finset V, (∑ x∈S,R x)%4=(2*(∑ x∈S,B x))%4 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [sum_insert hx,sum_insert hx,mul_add,Nat.add_mod,Nat.add_mod (2*B x),r x,ih]
  simp_rw [←k]
  rw [←Nat.cast_sum,cutTest,exact_cut C a f g ha hf hg,Nat.add_sub_cancel_left]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
  change (∑ x, B x)%2=(3*(∑ x, R x)/2)%2
  have l := sm univ
  omega

end
end Q3798Cross

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Cross
open Q3798Graph Q3798Plane Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def pairMass {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (C : Code I V) (i : I) (u : P) (f g : V → F) : F :=
    cutTest C (fun _ => 0) f g + cutTest C (atSite C i u) f g +
      ∑ x, if C.X x i=0 ∧ row C (atSite C i u) x=2 then f x*g x else 0

lemma local_bits (n : 5≤Fintype.card I) (i : I) (u : P)
    (f g : pinned G p → F) (hf : ∀ x w,f (x+w)=f x+f w)
    (hg : ∀ x w,g (x+w)=g x+g w) :
    let C := coding G reg p hc
    (∑ x : pinned G p, if dec x.val∈parts G tour then atSite C i u x * (f x*g x) else 0) =
      pairMass C i u f g := by
  intro C
  let a := atSite C i u
  rw [pairMass,←cut_sum C (fun _ => 0) f g (by simp) hf hg,
    ←cut_sum C (atSite C i u) f g (plus_site C i u) hf hg,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases nx : x=0
  · subst x
    have e := hf 0 0;rw [zero_add,dbl] at e
    simp [testBit,e]
  have r : row C (fun _ => 0) x=2 ↔ dec x.val ∈ parts G tour := correct G reg p hc n x nx
  by_cases flat : C.X x i=0
  · have no : dec x.val∉parts G tour := fun e =>
      ((good_parts G reg p hc x).mpr e).1 i flat
    have ax : atSite C i u x=0 := by simp [atSite,flat,det]
    simp only [no,if_false,ax,flat,true_and,r,zero_add,testBit,dbl]
  by_cases ax : atSite C i u x=0
  · have e : row C (atSite C i u) x = row C (fun _ => 0) x := by
      unfold row
      refine sum_congr rfl fun w _ => if_congr ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨?_,h.2⟩⟩ rfl rfl
      exact (by decide : ∀ r s t:P,r≠0 → det r s=0 → det r t=0 → det t s=0)
        (C.X x i) u (C.X w i) flat ax (h.2 i)
    simp only [ax,zero_mul,ite_self,true_and,e,r,flat,false_and,if_false,add_zero,dbl]
  have h1 : atSite C i u x=1 := ((by decide : ∀ t:F,t=0 ∨ t=1) _).resolve_left ax
  simp only [h1,one_mul,one_ne_zero,false_and,if_false,flat,add_zero,true_and,r,testBit]

end
end Q3798Cross

open Q3798Graph Q3798Plane Q3798Fourier Q3798Cross in
open scoped Classical in
theorem quartic_two_pin_omission_transfer {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I)
    (u : I → P) (b : F) (j k : G.edgeSet) :
    let C := coding G reg p hc
    let f := fun x : pinned G p => x.val j
    let g := fun x : pinned G p => x.val k
    (∑ x : pinned G p, if dec x.val ∈ parts G tour ∧ form (C.X x) u=b
      then f x*g x else 0) =
      (1+b) * cutTest C (fun _ => 0) f g + ∑ i, pairMass C i (u i) f g := by
  intro C f g
  have hf : ∀ x w,f (x+w)=f x+f w := fun x y => rfl
  have hg : ∀ x w,g (x+w)=g x+g w := fun x y => rfl
  have d (i) := local_bits G reg p hc n i (u i) f g hf hg
  change ∀ i,(∑ x : pinned G p, if dec x.val∈parts G tour then
    atSite C i (u i) x * (f x*g x) else 0) = pairMass C i (u i) f g at d
  simp_rw [←d]
  rw [←cut_sum C (fun _ => 0) f g (by simp) hf hg,mul_sum,
    sum_comm (s:=univ) (t:=univ) (f:=fun i (x : pinned G p) => if dec x.val∈parts G tour
      then atSite C i (u i) x * (f x*g x) else 0),←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases nx : x=0
  · subst x;simp [testBit,f]
  have r : Q3798Pins.row C (fun _ => 0) x=2 ↔ dec x.val ∈ parts G tour := correct G reg p hc n x nx
  by_cases h : dec x.val∈parts G tour
  · simp only [h,if_true,true_and,r,testBit,←sum_mul,←add_mul]
    have e : (∑ i,atSite C i (u i) x)=form (C.X x) u := rfl
    have t : ∀ q b:F, 1+b+q=(if q=b then 1 else 0) := by decide
    rw [e,t,ite_mul,one_mul,zero_mul]
  simp [h,r]

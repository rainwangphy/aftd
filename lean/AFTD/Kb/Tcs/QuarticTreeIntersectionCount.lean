import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticOrderedForestPairs
import AFTD.Kb.Tcs.QuarticCycleCountEvenOrOne
import AFTD.Kb.Tcs.QuarticAlternatingFiberModFour
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# quartic_tree_intersection_count

Topic: graphs   Node: 9b248699fd35

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Count tree partitions by even complements of unions. On the space of even masks take the boundary of the intersection and omit one redundant coordinate. This is an alternating bilinear map. The boundary of the full graph is a nonzero target by odd degrees, so the translated fiber and the zero fiber agree modulo four.

Let a finite simple graph on m≥4 vertices have 2m−2 edges and at least four odd vertices. Its number of unordered partitions into two spanning trees is congruent modulo four to the number of ordered pairs of even edge sets with even intersection.
-/

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
namespace Q3798Graph
open Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma space_sum {A : Type*} [AddCommMonoid A] (f : Finset G.edgeSet → A) :
    ∑ x : space G, f (dec x.val) = ∑ X ∈ family G, f X := by
  apply sum_bij (fun x _ => dec x.val)
  · intro x _;rw [even_mem,enc_dec];exact x.property
  · intro x _ y _ eq
    exact Subtype.ext (by simpa only [enc_dec] using congrArg enc eq)
  · intro X h
    exact ⟨⟨enc X,(even_mem _ _).mp h⟩,mem_univ _,dec_enc X⟩
  · intros;rfl

lemma space_dim (size : Fintype.card G.edgeSet+2=2*Fintype.card I) (n : 4≤Fintype.card I) :
    Fintype.card I-1 ≤ Module.finrank F (space G) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have c : Fintype.card (space G)=(family G).card := by simpa using space_sum G (fun _ => (1:ℕ))
  have t := quartic_incidence_connectivity_count G univ
  rw [Q3798.cnt,filter_true_of_mem (fun x _ => subset_univ x),←c,
    Q3798Fourier.count,card_univ,←pow_add] at t
  have e : (2:ℕ)^(Fintype.card G.edgeSet+1) ≤ 2^(Module.finrank F (space G)+Fintype.card I) := by
    rw [t,pow_succ']
    exact Nat.mul_le_mul_right _ (labels_size G univ).1
  have r := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  omega

def short (w : I) (x : I → F) (i : Out w) := x i.val

lemma short_eq (w : I) (a b : G.edgeSet → F) :
    short w (bd G a)=short w (bd G b) ↔ bd G a=bd G b := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have e (i) (hi : i≠w) : bd G a i=bd G b i := congrFun h ⟨i,hi⟩
  funext i
  by_cases k : i=w
  · subst i
    have t : (∑ i ∈ univ.erase w, bd G a i)=(∑ i ∈ univ.erase w, bd G b i) :=
      sum_congr rfl (fun j hj => e j (mem_erase.mp hj).1)
    have s := (bd_sum G a).trans (bd_sum G b).symm
    rw [←add_sum_erase _ _ (mem_univ w),←add_sum_erase _ (bd G b) (mem_univ w),t] at s
    exact add_right_cancel s
  exact e i k

def pairing (w : I) : space G →ₗ[F] space G →ₗ[F] (Out w → F) :=
  LinearMap.mk₂ F (fun x y : space G => short w (bd G (x.val*y.val)))
    (by
      intro x y z
      change short w (bd G ((x.val+y.val)*z.val))=_
      rw [add_mul,bd_add];rfl)
    (by
      intro c x y
      change short w (bd G ((c • x.val)*y.val))=_
      rw [smul_mul_assoc,bd_smul];rfl)
    (by
      intro x y z
      change short w (bd G (x.val*(y.val+z.val)))=_
      rw [mul_add,bd_add];rfl)
    (by
      intro c x y
      change short w (bd G (x.val*(c • y.val)))=_
      rw [mul_smul_comm,bd_smul];rfl)

lemma paired (w : I) (x y : space G) : pairing G w x y=short w (bd G (x.val*y.val)) := rfl

lemma zero_bd : bd G 0=0 := by ext;simp [bd]
lemma test_pair (w : I) (x y : space G) :
    pairing G w x y=0 ↔ dec x.val ∩ dec y.val∈family G := by
  rw [paired,even_mem,enc_inter,enc_dec,enc_dec]
  have z : short w (bd G 0)=0 := by rw [zero_bd];rfl
  rw [←z,short_eq,zero_bd]
  rfl

lemma test_target (w : I) (x y : space G) :
    pairing G w x y=short w (bd G (enc univ)) ↔ (dec x.val ∪ dec y.val)ᶜ∈family G := by
  rw [paired,short_eq,even_mem,enc_add,enc_dec,enc_dec]
  have one : enc (univ : Finset G.edgeSet)=(fun _ => 1) := by ext;simp [enc]
  change _ ↔ bd G ((fun _ => (1:F))+x.val+y.val+x.val*y.val)=0
  rw [←one,bd_add,bd_add,bd_add,show bd G x.val=0 from x.property,
    show bd G y.val=0 from y.property,add_zero,add_zero]
  exact ⟨fun e => by rw [e,dbl],fun e => add_left_cancel (e.trans (dbl _).symm)⟩

lemma comparison (h : 4≤(oddSites G).card) (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (n : 4≤Fintype.card I) :
    (∑ X ∈ family G, ∑ Y ∈ family G, if (X ∪ Y)ᶜ∈family G then 1 else 0) % 4 =
    (∑ X ∈ family G, ∑ Y ∈ family G, if X ∩ Y∈family G then 1 else 0) % 4 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let w := Classical.arbitrary I
  have pos : short w (bd G (enc univ))≠0 := by
    intro e
    have z : short w (bd G 0)=0 := by rw [zero_bd];rfl
    have k := (short_eq G w _ _).mp (e.trans z.symm)
    rw [zero_bd] at k
    simp [oddSites,k] at h
  have sym (x y) : pairing G w x y=pairing G w y x := by rw [paired,paired,mul_comm]
  have diag (x) : pairing G w x x=0 := by
    rw [test_pair,inter_self,even_mem,enc_dec];exact x.property
  have d := space_dim G size n
  have q := quartic_alternating_fiber_mod_four (pairing G w) sym diag (le_trans (by omega : 3≤Fintype.card I-1) d)
    (by rw [Module.finrank_pi,noVertex];exact d) _ pos
  simp_rw [test_target,test_pair] at q
  rw [←space_sum G (fun X => ∑ Y ∈ family G, if (X ∪ Y)ᶜ∈family G then (1:ℕ) else 0),
    ←space_sum G (fun X => ∑ Y ∈ family G, if X ∩ Y∈family G then (1:ℕ) else 0)]
  have e (X : Finset G.edgeSet) := space_sum G (fun Y => if (X ∪ Y)ᶜ∈family G then (1:ℕ) else 0)
  have t (X : Finset G.edgeSet) := space_sum G (fun Y => if X ∩ Y∈family G then (1:ℕ) else 0)
  simp_rw [e,t] at q
  exact q
end
end Q3798Graph

theorem quartic_tree_intersection_count {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (h : 4≤(Q3798Graph.oddSites G).card) :
    (Nat.card (Q3798Graph.unord G SimpleGraph.IsTree) : ZMod 4)=
      ∑ X ∈ Q3798Graph.family G, ∑ Y ∈ Q3798Graph.family G,
        if X ∩ Y∈Q3798Graph.family G then (1:ZMod 4) else 0 := by
  have t := quartic_tree_pair_completion_sum (E:=G.edgeSet) (by omega)
    (Q3798Graph.family G) (quartic_cycle_count_even_or_one G _ (Q3798Graph.family_spec G))
    (fun a ha b hb => Q3798Graph.omissions G h _ _ ha hb)
    (Nat.card (Q3798Graph.unord G SimpleGraph.IsTree))
    (quartic_ordered_forest_pairs G (by omega) size _ (Q3798Graph.family_spec G))
  have u := t.trans (Q3798Graph.comparison G h size n)
  have r := (ZMod.natCast_eq_natCast_iff _ _ 4).mpr u
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using r

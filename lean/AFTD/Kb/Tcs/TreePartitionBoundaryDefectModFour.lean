import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingAffineFibersModFour
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.TreePartitionExtensionParity
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# tree_partition_boundary_defect_mod_four

Topic: graphs   Node: 9d3f0278b513

Provenance: original. Related work: OP-3798. A boundary refinement of the congruence in quartic_tree_intersection_count. Compare https://arxiv.org/abs/2304.05299 Theorem 5.17 for the unrefined tree count on deleting a vertex in a quartic graph. Experiment 68763.

In a finite simple graph on n at least four vertices with 2n−2 edges and at least four vertices of odd degree, fix any binary edge vector z. Count ordered partitions into two spanning trees whose first part has the same boundary, or odd-degree vector, as z. Add twice the number of ordered partitions into a first set Y with that same boundary and its complement such that the product of their numbers of even edge subsets is two. The latter means one part is a forest and the other has exactly one nonempty even subset. This total equals the number of unordered partitions into two spanning trees without boundary restrictions, modulo four.
-/

open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
namespace Q3798BoundaryMass
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

def wt (Y : Finset G.edgeSet) : ZMod 4 :=
  (if Y∈parts G SimpleGraph.IsTree then 1 else 0) +
  if Q3798.cnt (family G) Y * Q3798.cnt (family G) Yᶜ = 2 then 2 else 0

lemma wt_eq [Nonempty I] (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (Y : Finset G.edgeSet) :
    wt G Y=∑ C ∈ family G,if Y∩C∈family G then (1:ZMod 4) else 0 := by
  have eq : Y∈parts G SimpleGraph.IsTree ↔
      Q3798.cnt (family G) Y * Q3798.cnt (family G) Yᶜ=1 := by
    have prod (a b : ℕ) : a*b=1 ↔ a=1 ∧ b=1 := by
      constructor
      · intro h
        cases a <;> cases b <;> simp [Nat.succ_mul,Nat.mul_succ] at * <;> omega
      rintro ⟨rfl,rfl⟩;rfl
    rw [parts_mem,trees,trees,prod]
    have c := card_add_card_compl Y
    refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun ⟨a,b⟩ => ?_⟩
    have p := budget G _ a
    have q := budget G _ b
    exact ⟨⟨a,by omega⟩,⟨b,by omega⟩⟩
  rw [sum_boole]
  change wt G Y=((both G Y).card:ZMod 4)
  obtain ⟨k,a⟩ := cnt_power G Y
  obtain ⟨l,b⟩ := cnt_power G Yᶜ
  rw [both_count,wt]
  simp only [eq,a,b,←pow_add]
  generalize k+l=d
  match d with
  | 0 => decide
  | 1 => decide
  | m+2 =>
    have h : 2 < (2:ℕ)^(m+2) :=
      lt_of_lt_of_le (by decide : 2<(2:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [if_neg (by omega),if_neg (by omega),Nat.cast_pow,Nat.cast_ofNat,pow_add,
      show (2:ZMod 4)^2=0 by decide,mul_zero,zero_add]

def shift (w : I) (z : G.edgeSet → F) : space G →ₗ[F] (Out w → F) where
  toFun x := short w (bd G (x.val*z))
  map_add' x y := by
    change short w (bd G ((x.val+y.val)*z))=_
    rw [add_mul,bd_add];rfl
  map_smul' a x := by
    change short w (bd G ((a • x.val)*z))=_
    rw [smul_mul_assoc,bd_smul];rfl

lemma rows (w : I) (z : G.edgeSet → F) (y x : space G) :
    dec (y.val+z) ∩ dec x.val ∈ family G ↔ pairing G w x y = shift G w z x := by
  rw [even_mem,enc_inter,enc_dec,enc_dec]
  change bd G ((y.val+z)*x.val) = 0 ↔ _
  rw [mul_comm,mul_add,bd_add,paired]
  change _ ↔ short w (bd G (x.val*y.val)) = short w (bd G (x.val*z))
  rw [short_eq]
  exact ⟨fun h => add_right_cancel (h.trans (dbl _).symm),fun h => by rw [h,dbl]⟩

lemma targets (z : G.edgeSet → F) (u : Finset G.edgeSet → ZMod 4) :
    (∑ Y : Finset G.edgeSet, if bd G (enc Y)=bd G z then u Y else 0) =
    ∑ y : space G, u (dec (y.val+z)) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun y _ => dec (y.val+z))
  · intro y hy
    rw [mem_filter,enc_dec,bd_add,show bd G y.val=0 from y.property,zero_add]
    exact ⟨mem_univ _,rfl⟩
  · intro x _ y _ e
    apply Subtype.ext
    have h := congrArg enc e
    rw [enc_dec,enc_dec] at h
    exact add_right_cancel h
  · intro Y hY
    refine ⟨⟨enc Y+z,?_⟩,mem_univ _,?_⟩
    · change bd G (enc Y+z)=0
      rw [bd_add,(mem_filter.mp hY).2,dbl]
    · change dec (enc Y+z+z)=Y
      rw [add_assoc,dbl,add_zero,dec_enc]
  · intros;rfl

lemma series [Nonempty I] (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (w : I) (z : G.edgeSet → F) :
    (∑ Y : Finset G.edgeSet, if bd G (enc Y)=bd G z then wt G Y else 0) =
    ∑ x : space G,∑ y : space G,if pairing G w x y=shift G w z x then (1:ZMod 4) else 0 := by
  rw [targets,sum_comm (s:=univ) (t:=univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [wt_eq G size,←space_sum G (fun C => if dec (y.val+z) ∩ C∈family G then (1:ZMod 4) else 0)]
  simp only [rows G w]

end
end Q3798BoundaryMass

open Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem tree_partition_boundary_defect_mod_four {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 4≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (h : 4≤(oddSites G).card) (z : G.edgeSet → F) :
    (∑ Y ∈ parts G SimpleGraph.IsTree, if bd G (enc Y)=bd G z then (1:ZMod 4) else 0) +
      2*(∑ Y : Finset G.edgeSet, if bd G (enc Y)=bd G z ∧
        Q3798.cnt (family G) Y * Q3798.cnt (family G) Yᶜ=2 then (1:ZMod 4) else 0) =
    (Nat.card (unord G SimpleGraph.IsTree):ZMod 4) := by
  open Q3798BoundaryMass in
    haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    let w := Classical.arbitrary I
    have sym (x y) : pairing G w x y=pairing G w y x := by rw [paired,paired,mul_comm]
    have diag (x) : pairing G w x x=0 := by
      rw [test_pair,inter_self,even_mem,enc_dec];exact x.property
    have d := space_dim G size n
    obtain ⟨t,_,b,_,eq⟩ := alternating_affine_fibers_mod_four (pairing G w) sym diag
      (by omega) (by rw [Module.finrank_pi,noVertex];exact d)
    have k : ∀ a : space G →ₗ[F] (Out w → F), t a 0=0 := by
      intro a
      have q := b a 0 0
      rw [zero_add] at q
      exact add_left_cancel ((add_zero _).trans q).symm
    have r := eq (shift G w z) 0 0
    simp only [k,LinearMap.zero_apply,add_zero] at r
    have i : (∑ Y : Finset G.edgeSet,if bd G (enc Y)=bd G z then wt G Y else 0) =
        (Nat.card (unord G SimpleGraph.IsTree):ZMod 4) := by
      rw [series G size w,r,quartic_tree_intersection_count G n size h]
      rw [←space_sum G (fun X => ∑ C ∈ family G, if X∩C∈family G then (1:ZMod 4) else 0)]
      refine sum_congr rfl fun x _ => ?_
      rw [←space_sum G (fun C => if dec x.val ∩ C∈family G then (1:ZMod 4) else 0)]
      simp only [test_pair]
    rw [←i,←univ_inter (parts G SimpleGraph.IsTree),←filter_mem_eq_inter,sum_filter,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    unfold Q3798BoundaryMass.wt
    by_cases hY : bd G (enc Y)=bd G z
    · simp only [hY,if_true,true_and,mul_ite,mul_one,mul_zero]
    simp [hY]

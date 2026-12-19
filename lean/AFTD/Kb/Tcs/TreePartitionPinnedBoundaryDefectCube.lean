import AFTD.Prelude
import AFTD.Kb.Tcs.TreePartitionBoundaryDefectModFour
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# tree_partition_pinned_boundary_defect_cube

Topic: graphs   Node: 5c32138b8ea8

Provenance: original. Related work: OP-3798. Version of tree_partition_boundary_defect_mod_four with arbitrary pin values, in the spirit of tree_partition_boundary_pins_degree. Experiment 68772.

In a finite simple graph on a nonempty set of n vertices with 2n−2 edges, prescribe binary membership values p for the first part Y on any set A of edges. Let binary vectors u indexed by J vary freely with at least |A|+2 parameters, let z be an edge vector, and let l be any binary linear map from the parameter vectors to edge vectors. For each u require the boundary of Y to be that of z+l(u). Count one for each ordered pair of complementary spanning trees satisfying these conditions and two for each ordered split satisfying them in which the product of the numbers of even subsets of Y and of its complement is two. The sum over all u, with multiplicities, is divisible by four.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3800
namespace Q3798PinnedCube
open Q3798Graph Q3798Fourier Q3798Plane Q3798BoundaryMass
open scoped Classical
noncomputable section

lemma affine4 {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (h : V → W) (ah : ∀ x y,h (x+y)=h x+h y)
    (size : 4*Fintype.card W ≤ Fintype.card V) (s : W) :
    (∑ x,if h x=s then (1:D) else 0) = 0 := by
  by_cases a : ∃ x,h x=s
  · obtain ⟨x,rfl⟩ := a
    refine Eq.trans ?_ (ker4 h ah size)
    apply Fintype.sum_equiv (Equiv.addRight x)
    intro y
    simp only [Equiv.coe_addRight,ah,show h y+h x=0 ↔ h y=h x from
      ⟨fun e => add_right_cancel (e.trans (dbl _).symm),fun e => by rw [e,dbl]⟩]
  exact sum_eq_zero fun x _ => if_neg (fun e => a ⟨x,e⟩)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (G : SimpleGraph I) [DecidableRel G.Adj]

lemma encodeSum (f : Finset G.edgeSet → D) :
    (∑ Y,f Y) = ∑ y : G.edgeSet → F,f (dec y) := by
  let e : Finset G.edgeSet ≃ (G.edgeSet → F) := ⟨enc,dec,dec_enc,enc_dec⟩
  exact Fintype.sum_equiv e _ _ (fun Y => (congrArg f (dec_enc Y)).symm)

lemma cell (w : I) (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (A : Finset G.edgeSet) (p : A → F) (z : G.edgeSet → F)
    (l : (J → F) →ₗ[F] (G.edgeSet → F))
    (d : A.card+2 ≤ Fintype.card J) (C : Finset G.edgeSet) :
    (∑ u : J → F, ∑ Y : Finset G.edgeSet, if bd G (enc Y)=bd G (z+l u) ∧
      (∀ e : A, enc Y e.val=p e) ∧ Y∩C∈family G then (1:D) else 0) = 0 := by
  let U := (J → F) × (G.edgeSet → F)
  let W := (Out w → F) × (A → F) × (Out w → F)
  let b := fun a : U => ((short w (bd G (a.2+l a.1)),fun e : A => a.2 e.val,
      short w (bd G (a.2*enc C))) : W)
  have ab (a b' : U) : b (a+b')=b a+b b' := by
    have a1 : (a+b').1=a.1+b'.1 := rfl
    have a2 : (a+b').2=a.2+b'.2 := rfl
    simp only [b,a1,a2,map_add,add_mul]
    rw [add_add_add_comm a.2 b'.2]
    simp only [bd_add]
    rfl
  have dim : 4*Fintype.card W ≤ Fintype.card U := by
    have e : 2+Module.finrank F W ≤ Module.finrank F U := by
      simp only [W,U,Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,noVertex]
      omega
    rw [Q3798Fourier.count W,Q3798Fourier.count U,show (4:ℕ)=2^2 by rfl,←pow_add]
    exact Nat.pow_le_pow_right (by decide) e
  have m := affine4 b ab dim (short w (bd G z),p,short w (bd G 0))
  unfold U at m
  rw [Fintype.sum_prod_type] at m
  refine Eq.trans ?_ m
  refine sum_congr rfl fun u _ => ?_
  rw [encodeSum]
  refine sum_congr rfl fun y _ => ?_
  have eq : bd G (y+l u)=bd G z ↔ bd G y=bd G (z+l u) := by
    rw [bd_add,bd_add]
    exact ⟨fun h => by rw [←h,add_assoc,dbl,add_zero],
      fun h => by rw [h,add_assoc,dbl,add_zero]⟩
  simp only [b,Prod.mk.injEq,short_eq,eq,even_mem,enc_inter,enc_dec,
    (funext_iff (f:=fun e : A => y e.val) (g:=p))]
  rw [zero_bd]
  rfl

end
end Q3798PinnedCube

open Finset Q3798Graph Q3798Fourier in
open scoped Classical in
theorem tree_partition_pinned_boundary_defect_cube {I J : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    (G : SimpleGraph I) [DecidableRel G.Adj]
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (A : Finset G.edgeSet) (p : A → F) (z : G.edgeSet → F)
    (l : (J → F) →ₗ[F] (G.edgeSet → F))
    (d : A.card+2 ≤ Fintype.card J) :
    (∑ u : J → F, ∑ Y : Finset G.edgeSet,
      if bd G (enc Y)=bd G (z+l u) ∧ (∀ e : A, enc Y e.val=p e) then
        (if Y∈parts G SimpleGraph.IsTree then (1:ZMod 4) else 0) +
        (if Q3798.cnt (family G) Y * Q3798.cnt (family G) Yᶜ=2 then (2:ZMod 4) else 0)
      else 0) = 0 := by
  open Q3798BoundaryMass Q3798PinnedCube in
    let w := Classical.arbitrary I
    let q (u : J → F) (Y : Finset G.edgeSet) :
        Prop := bd G (enc Y)=bd G (z+l u) ∧ (∀ e : A, enc Y e.val=p e)
    have e (u : J → F) (Y : Finset G.edgeSet) :
        (if q u Y then wt G Y else 0) =
        ∑ C ∈ family G, if bd G (enc Y)=bd G (z+l u) ∧
          (∀ e : A, enc Y e.val=p e) ∧ Y∩C∈family G then (1:ZMod 4) else 0 := by
      rw [wt_eq G size]
      by_cases h : q u Y
      · rw [if_pos h]
        simp [h.1,h.2]
      rw [if_neg h]
      exact (sum_eq_zero fun C _ => if_neg (fun k => h ⟨k.1,k.2.1⟩)).symm
    change (∑ u,∑ Y,if q u Y then wt G Y else 0)=0
    simp_rw [e]
    conv_lhs =>
      arg 2
      ext u
      rw [sum_comm]
    rw [sum_comm]
    exact sum_eq_zero fun C _ => cell G w size A p z l d C

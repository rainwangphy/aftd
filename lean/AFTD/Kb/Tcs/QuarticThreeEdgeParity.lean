import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C

/-!
# quartic_three_edge_parity

Topic: graphs   Node: ba53dd382dc1

Provenance: original. Related work: OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299, Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf, Theorem 2.1. Pin p to zero. For each linear bit, the three nonzero pairs of bit values occur equally often on compatible ordered pairs. Polarize the resulting identity at the bits of e and f. On the slice where both are one, the compatible row size contributes two modulo four exactly on Hamilton partitions. Apply the two-edge mass comparison three times.

For any three distinct edges p,e,f in a connected simple quartic graph of order at least five, count Hamilton decompositions with e and f together opposite p. Select the cycle avoiding p by its edge set, counting each such decomposition once. Twice this count modulo four equals the sum over the three edge pairs of their unordered spanning-tree partition counts after deleting the pair, with a summand defined to be zero whenever the two edges share an endpoint.
-/

open Finset
set_option maxHeartbeats 5400000
set_option maxRecDepth 3800
namespace Q3798Pins
open Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
    (C : Code I V)

lemma total_four (n : 5 ≤ Fintype.card I) :
    4 ∣ edges C (fun _ => True) := by
  let f := fun _ : V => (0 : Fin 0 → F)
  have e : (fun _ : V => True)=(fun x => f x=0) := by ext;simp [f]
  rw [e]
  apply div_edges C f (by simp [f]) ∅
  · simp
  · simp;omega
  simp

lemma half_even (s : V → F) (ad : ∀ x y, s (x+y)=s x+s y)
    (n : 5 ≤ Fintype.card I) :
    2 ∣ edges C (fun x => s x=0) := by
  have z : s 0=0 := by have b := ad 0 0; rw [zero_add,dbl] at b; exact b
  rw [←ZMod.natCast_eq_zero_iff]
  simp only [edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_eq_zero
  intro x _
  by_cases a : x=0
  · subst x
    have h (y) : compat (C.X 0) (C.X y) := by intro i;rw [c0];simp [det]
    simp only [z,h,true_and,and_true]
    obtain ⟨d,e,k⟩ := kernel_size s ad
    rw [C.size,ZMod.card] at k
    have b : d≠0 := by
      intro q
      have l : (2:ℕ)^5≤2^Fintype.card I := Nat.pow_le_pow_right (by decide) n
      rw [q] at k;norm_num at k;omega
    have r := congrArg (Nat.cast (R:=F)) e
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_pow,
      Nat.cast_ofNat,show (2:F)=0 by decide,zero_pow b] using r
  by_cases h : s x=0
  · apply pair_off _ a
    intro y
    have k : compat (C.X x) (C.X (y+x)) ↔ compat (C.X x) (C.X y) := by
      simp [compat,C.ad,det_add,det_self]
    simp only [h,ad,add_zero,k]
  simp [h]

def polarWeight (s t : V → F) := ∑ x, if s x≠0 ∧ t x≠0 then row C (fun _ => 0) x else 0

lemma polar (s t : V → F) (hs : ∀ x y,s (x+y)=s x+s y) (ht : ∀ x y,t (x+y)=t x+t y)
    (n : 5 ≤ Fintype.card I) :
    polarWeight C s t % 4 =
      (edges C (fun x => s x=0) + edges C (fun x => t x=0) +
      edges C (fun x => s x=t x)) % 4 := by
  let z := fun _ : V => (0:F)
  let u := fun x => s x+t x
  have h (p : V → F) (hp : ∀ x y, p (x+y)=p x+p y) :
      2 * edges C (fun _ => True) =
      2 * edges C (fun x => p x=0)+3*outside C z p := by
    simpa only [z,true_and] using orbit C z p (by simp [z]) hp
  have l := h s hs
  have r := h t ht
  have a (x y) : u (x+y)=u x+u y := by unfold u;rw [hs,ht,add_add_add_comm]
  have b := h u a
  have d := half_even C u a n
  have f := total_four C n
  have e : (fun x => u x=0)=(fun x => s x=t x) := by
    funext x
    exact propext ⟨fun k => add_right_cancel (k.trans (dbl _).symm),fun k => by unfold u;rw [k,dbl]⟩
  rw [e] at b d
  have k : outside C z s+outside C z t=outside C z u+2*polarWeight C s t := by
    unfold outside polarWeight
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases (by decide : ∀ c:F,c=0 ∨ c=1) (s x) with i|i <;>
      rcases (by decide : ∀ c:F,c=0 ∨ c=1) (t x) with j|j <;> simp [u,z,i,j,dbl,two_mul]
  omega

end
end Q3798Pins

namespace Q3798Graph
open Q3798Fourier Q3798Pins Q3798Plane
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def pinnedTours (e f : G.edgeSet) :=
  (parts G tour).filter fun X => p∉X ∧ e∈X ∧ f∈X

lemma row_value (n : 5 ≤ Fintype.card I) (x : pinned G p) (ne : x≠0) :
    (row (coding G reg p hc) (fun _ => 0) x : ZMod 4) =
    if dec x.val ∈ parts G tour then 2 else 0 := by
  let C := coding G reg p hc
  let a := fun _ : pinned G p => (0:F)
  have id : row C a x =
      ∑ y, if compat (C.X x) (C.X y) then (1:ℕ) else 0 := by simp [row,a]
  by_cases t : dec x.val ∈ parts G tour
  · rw [if_pos t]
    have e := ((good_parts G reg p hc x).mpr t).2
    change (row C a x : ZMod 4)=2
    rw [id,e];rfl
  rw [if_neg t,ZMod.natCast_eq_zero_iff]
  by_contra k
  exact t (parts_of_two G reg p hc n x ne (row_two C a x ne k (fun _ _ => rfl)))

lemma weight_tours (e f : G.edgeSet) (n : 5 ≤ Fintype.card I) :
    polarWeight (coding G reg p hc) (fun x => x.val e) (fun x => x.val f) % 4 =
      (2*(pinnedTours G p e f).card) % 4 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  let b (X : Finset G.edgeSet) : ZMod 4 :=
    if X ∈ parts G tour ∧ e ∈ X ∧ f ∈ X then 1 else 0
  have eq (x : pinned G p) :
      (if x.val e≠0 ∧ x.val f≠0 then
       (row (coding G reg p hc) (fun _ => 0) x : ZMod 4) else 0)=2*b (dec x.val) := by
    have h (r : G.edgeSet) : r∈dec x.val ↔ x.val r≠0 := by
      rw [←not_iff_not,←enc_zero,enc_dec,not_not]
    by_cases k : x.val e≠0 ∧ x.val f≠0
    · rw [if_pos k,row_value G reg p hc n x (by intro w;subst x;exact k.1 rfl)]
      by_cases t : dec x.val ∈ parts G tour <;> simp [b,t,h,k]
    simp [b,h,k]
  simp only [polarWeight,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_congr rfl (fun x _ => eq x),←mul_sum,pin_sum G p b]
  unfold b
  rw [sum_boole]
  have s : ((family G).filter fun X => p∉X).filter (fun X => X∈parts G tour ∧ e∈X ∧ f∈X) =
      pinnedTours G p e f := by
    ext X
    simp only [pinnedTours,mem_filter]
    exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨tour_mem G _ h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  rw [s]

end
end Q3798Graph

open scoped Classical in
theorem quartic_three_edge_parity {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (p e f : G.edgeSet)
    (pe : p≠e) (pf : p≠f) (ef : e≠f) :
    (2*(Q3798Graph.pinnedTours G p e f).card) % 4 =
    (Q3798Graph.removedTrees G p e + Q3798Graph.removedTrees G p f +
      Q3798Graph.removedTrees G e f) % 4 := by
  classical
  let C := Q3798Graph.coding G reg p hc
  let a := fun x : Q3798Graph.pinned G p => x.val e
  let b := fun x : Q3798Graph.pinned G p => x.val f
  have h := Q3798Pins.polar C a b (fun _ _ => rfl) (fun _ _ => rfl) n
  rw [←Q3798Graph.weight_tours G reg p hc e f n,h]
  have k (r : G.edgeSet) (pr : p≠r) :
      Q3798Pins.edges C (fun x => x.val r=0) % 4=Q3798Graph.removedTrees G p r % 4 := by
    have u := quartic_two_edge_tree_mass G reg hc n p p r pr
    have z : (fun x : Q3798Graph.pinned G p => x.val p=x.val r)=(fun x => x.val r=0) := by
      funext x;rw [Q3798Graph.pin_bit];exact propext eq_comm
    rw [Q3798Graph.equalMass,z] at u
    exact u
  have u : Q3798Pins.edges C (fun x => a x=b x) % 4=Q3798Graph.removedTrees G e f % 4 :=
    quartic_two_edge_tree_mass G reg hc n p e f ef
  exact Nat.ModEq.add (Nat.ModEq.add (k e pe) (k f pf)) u

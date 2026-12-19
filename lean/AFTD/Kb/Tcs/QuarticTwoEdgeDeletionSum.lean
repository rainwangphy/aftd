import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C

/-!
# quartic_two_edge_deletion_sum

Topic: graphs   Node: f669a9c0d881

Provenance: original. Related work: OP-3798. Follows the three-edge identity https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ and tree-count congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798/ . Compare https://arxiv.org/pdf/2304.05299 Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1.

Let G be a connected simple graph on a finite type I of n at least five vertices, regular of degree four. Fix any vertex v and any edge p. Write M for the number of unordered partitions of the edges of G minus v into two spanning trees on the remaining vertices. For any edge e let D(p,e) be zero if p and e have a common endpoint, including e=p, and otherwise the number of unordered partitions of all edges of G except p,e into two spanning trees on I. The sum of D(p,e) over all edges e is congruent modulo four to n times M.
-/

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600
open Finset
namespace Q3798Sum
open Q3798Pins Q3798Plane Q3798Fourier Q3798Graph
open scoped Classical
noncomputable section

section Orbit
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
    [Fintype V] (C : Code I V)

def K (x : V) : ℕ := row C (fun _ => 0) x
def active (v : I) : ℕ := ∑ x, if C.X x v≠0 then K C x else 0
def off (v : I) : ℕ := edges C (fun x => C.X x v=0)
def allPairs : ℕ := edges C (fun _ => True)

lemma localOrbit (v : I) :
    2*allPairs C = 2*off C v + 3*active C v := by
  let f := fun x y : V => if compat (C.X x) (C.X y) ∧ C.X x v ≠ 0 then 1 else (0:ℕ)
  have h : (∑ x, ∑ y, f x y) = active C v := by
    refine sum_congr rfl fun x _ => ?_
    by_cases e : C.X x v=0 <;> simp [e,K,row,f]
  have h' : (∑ x, ∑ y, f y x) = active C v := by rw [sum_comm,h]
  have h'' : (∑ x, ∑ y, f (x+y) y) = active C v := by
    rw [sum_comm,←h,sum_comm (f:=f)]
    exact sum_congr rfl fun y _ => Equiv.sum_comp (Equiv.addRight y) (fun x => f x y)
  have id (x y : V) :
      2*(if True ∧ True ∧ compat (C.X x) (C.X y) then 1 else (0:ℕ)) =
        2*(if C.X x v=0 ∧ C.X y v=0 ∧ compat (C.X x) (C.X y) then 1 else 0) +
        (f x y + f y x + f (x+y) y) := by
    have u : compat (C.X (x+y)) (C.X y) ↔ compat (C.X x) (C.X y) := by
      simp only [compat,C.ad,Pi.add_apply,add_det,det_self,add_zero]
    simp only [f,u,dual_compat (C.X y) (C.X x),true_and]
    simp only [C.ad,Pi.add_apply]
    by_cases c : compat (C.X x) (C.X y)
    · simp only [c,if_true,and_true,true_and]
      exact (by decide : ∀ a b : P, det a b=0 →
        2 * (1:ℕ) = 2*(if a=0 ∧ b=0 then 1 else 0)+
          ((if a≠0 then 1 else 0)+(if b≠0 then 1 else 0)+(if a+b≠0 then 1 else 0))) _ _ (c v)
    simp [c]
  have w := sum_congr (rfl : (univ : Finset V)=univ) fun x _ =>
    sum_congr (rfl : (univ : Finset V)=univ) fun y _ => id x y
  rw [show 3*active C v=active C v+active C v+active C v by omega]
  unfold allPairs off edges
  simp only [sum_add_distrib,h,h',h''] at w
  simp only [mul_sum]
  simp only [true_and] at w ⊢
  rw [w]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

lemma offMass (i : I) : (off C i : ZMod 4) = mass C i := by
  unfold off edges mass bucket
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : C.X x i=0 <;> simp [h]

end Orbit

variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (p : G.edgeSet)

def onEdge (e : G.edgeSet) := ∑ x : pinned G p, if x.val e ≠ 0 then
    K (coding G reg p hc) x else 0
def offEdge (e : G.edgeSet) := edges (coding G reg p hc) (fun x => x.val e=0)

lemma edgeOrbit (e : G.edgeSet) :
    2*allPairs (coding G reg p hc) =
    2*offEdge G reg hc p e + 3*onEdge G reg hc p e := by
  simpa only [allPairs,offEdge,onEdge,K,outside,true_and] using
    orbit (coding G reg p hc) (fun _=>0) (fun x=>x.val e) (by simp) (fun _ _=>rfl)

lemma edgeMass (n : 5 ≤ Fintype.card I) (e : G.edgeSet) :
    offEdge G reg hc p e % 4 = removedTrees G p e % 4 := by
  by_cases he : p=e
  · subst e
    obtain ⟨i,j,hi,_,_⟩ := ends G p
    have h : ∃ i, i∈p.val ∧ i∈p.val := ⟨i,by simp [hi]⟩
    rw [removedTrees,if_pos h,offEdge]
    simp only [pin_bit]
    exact Nat.mod_eq_zero_of_dvd (total_four _ n)
  have h := quartic_two_edge_tree_mass G reg hc n p p e he
  simpa only [equalMass,pin_bit,eq_comm (a:=(0:F)),offEdge] using h

lemma siteMass (n : 5 ≤ Fintype.card I) (v i : I) :
    off (coding G reg p hc) i % 4 = Nat.card (unord (drop G v) SimpleGraph.IsTree) % 4 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [offMass,Q3798Join.mass_tree G reg hc n p i v]

lemma countProj (x : pinned G p) :
    ∃ d, (dec x.val).card =
      (∑ i, if (coding G reg p hc).X x i≠0 then 1 else (0:ℕ)) + 2*d := by
  let U := dec x.val
  let k (i : I) := (U.filter fun e=>i∈e.val).card
  let z (i : I) := if k i=4 then 1 else (0:ℕ)
  have h (i : I) : k i =
      2*(if (coding G reg p hc).X x i≠0 then 1 else 0) + 4*z i := by
    have even : Even (k i) := (family_spec G U).mp (pin_mem G p x).1 i
    have sz : k i ≤ 4 := by
      have l : (U.filter fun e => i∈e.val) ⊆ star G i :=
        fun e he => (mem_star G i e).mpr (mem_filter.mp he).2
      exact (card_le_card l).trans (by rw [card_star,reg.degree_eq])
    have he : (coding G reg p hc).X x i≠0 ↔ k i=2 := by
      rw [← show (graph G U).degree i=k i from graph_degree G U i]
      exact full_degree G reg _ (pin_bd G p x) i
    simp only [he]
    unfold z
    obtain ⟨m,hm⟩ := even
    split_ifs <;> omega
  have H : (∑ i,k i) = 2*U.card := zero_count G U
  simp_rw [h] at H
  rw [sum_add_distrib,← mul_sum,← mul_sum] at H
  use ∑ i,z i
  change U.card=_
  omega

lemma balanceWord (n : 5 ≤ Fintype.card I) (x : pinned G p) :
    (∑ e, if x.val e≠0 then K (coding G reg p hc) x else 0) % 8 =
    (∑ i, if (coding G reg p hc).X x i≠0 then K (coding G reg p hc) x else 0) % 8 := by
  let C := coding G reg p hc
  by_cases hx : x=0
  · subst x
    simp [Q3798Plane.c0]
  have X : (univ.filter fun e => x.val e≠0) = dec x.val := by
    ext e
    simp only [dec,mem_filter,mem_univ,true_and]
    exact (by decide : ∀ a : F, a≠0 ↔ a=1) _
  rw [← sum_filter,← sum_filter,X,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  obtain ⟨d,h⟩ := countProj G reg hc p x
  rw [sum_boole,Nat.cast_id] at h
  by_cases h4 : 4 ∣ K C x
  · rw [h,add_mul]
    obtain ⟨l,hl⟩ := h4
    change K (coding G reg p hc) x=4*l at hl
    rw [hl,show 2*d*(4*l)=d*l*8 by ring,Nat.add_mul_mod_self_right]
  have hk := row_two C (fun _ => 0) x hx h4 (fun _ _ => rfl)
  have hfull := ((good_parts G reg p hc x).mpr (parts_of_two G reg p hc n x hx hk)).1
  have hn : (dec x.val).card=Fintype.card I := by
    have ho := (parts_mem G tour _).mp (parts_of_two G reg p hc n x hx hk)
    have t := regular_count _ ho.1.2
    have u := graph_size G (dec x.val)
    rw [Nat.card_eq_fintype_card] at u
    rw [u] at t
    omega
  simp only [filter_true_of_mem (fun i _ => hfull i),card_univ,hn]

lemma balanceAll (n : 5 ≤ Fintype.card I) :
    (∑ e, onEdge G reg hc p e) % 8 =
    (∑ i, active (coding G reg p hc) i) % 8 := by
  unfold onEdge active
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun i x =>
    if (coding G reg p hc).X x i≠0 then K (coding G reg p hc) x else 0)]
  exact Nat.ModEq.sum fun x _ => balanceWord G reg hc p n x

end
end Q3798Sum

open Q3798Graph in
open scoped Classical in
theorem quartic_two_edge_deletion_sum {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (v : I) (p : G.edgeSet) :
    (∑ e : G.edgeSet, removedTrees G p e) % 4 =
      (Fintype.card I * Nat.card (unord (drop G v) SimpleGraph.IsTree)) % 4 := by
  let C := Q3798Graph.coding G reg p hc
  have step (k a b : ℕ) (hk : 4 ∣ k) (eq : 2*k=2*a+3*b) : 2*a%8=b%8 := by omega
  have ht : 4 ∣ Q3798Sum.allPairs C := Q3798Pins.total_four C n
  have a : 2 * (∑ e, removedTrees G p e) ≡ ∑ e, Q3798Sum.onEdge G reg hc p e [MOD 8] := by
    rw [Finset.mul_sum]
    refine Nat.ModEq.sum fun e _ => ?_
    have u := step _ _ _ ht (Q3798Sum.edgeOrbit G reg hc p e)
    have q := Q3798Sum.edgeMass G reg hc p n e
    change 2*removedTrees G p e%8 = _
    omega
  have b : 2 * (Fintype.card I * Nat.card (unord (drop G v) SimpleGraph.IsTree)) ≡
      ∑ i, Q3798Sum.active C i [MOD 8] := by
    rw [show Fintype.card I * Nat.card (unord (drop G v) SimpleGraph.IsTree) =
        ∑ _ : I, Nat.card (unord (drop G v) SimpleGraph.IsTree) by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul], Finset.mul_sum]
    refine Nat.ModEq.sum fun i _ => ?_
    have u := step _ _ _ ht (Q3798Sum.localOrbit C i)
    have q := Q3798Sum.siteMass G reg hc p n v i
    change 2 * Nat.card (unord (drop G v) SimpleGraph.IsTree)%8=_
    dsimp only [C] at u ⊢
    omega
  have eq := (a.trans (Q3798Sum.balanceAll G reg hc p n)).trans b.symm
  unfold Nat.ModEq at eq
  omega

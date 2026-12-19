import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTwoEdgeDeletionSum
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount

/-!
# quartic_odd_triple_through_each_edge

Topic: graphs   Node: 31130fc33783

Provenance: helper lemma. OP-3798, IN-2355. Recover the initial proof in In2329Sum.lean. Apply the sum of the two-edge deletion residues, use connectivity to find a change across two incident edges and apply the three-edge parity theorem in each order.

Let G be a connected simple four-regular graph of odd order at least five, with two modulo four unordered spanning-tree partitions after deleting v. For each edge p there are two adjacent edges e and f, with p,e,f pairwise distinct, such that for each of these three edges an odd number of Hamilton decompositions place it on the opposite cycle from the other two.
-/

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600

open Q3798Graph in
open scoped Classical in
theorem quartic_odd_triple_through_each_edge {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (odd : Odd (Fintype.card I))
    (v : I) (m : Nat.card (unord (drop G v) SimpleGraph.IsTree) % 4 = 2)
    (p : G.edgeSet) :
    ∃ e f : G.edgeSet, p ≠ e ∧ p ≠ f ∧ e ≠ f ∧ (∃ i, i ∈ e.val ∧ i ∈ f.val) ∧
      Odd (pinnedTours G p e f).card ∧ Odd (pinnedTours G e f p).card ∧
        Odd (pinnedTours G f p e).card := by
  let c := fun e => removedTrees G p e % 4
  have even (e : G.edgeSet) : c e = 0 ∨ c e = 2 := by
    unfold c
    rw [← Q3798Sum.edgeMass G reg hc p n e]
    have he : 2 ∣ Q3798Sum.offEdge G reg hc p e :=
      Q3798Pins.half_even (coding G reg p hc) (fun x => x.val e) (fun _ _ => rfl) n
    omega
  have hp : c p = 0 := by
    obtain ⟨a,b,h,_,_⟩ := ends G p
    unfold c
    rw [removedTrees,if_pos (show ∃ i,i∈p.val ∧ i∈p.val from ⟨a,by simp [h]⟩)]
  have h : ∃ e f : G.edgeSet, c e ≠ c f ∧ (∃ i, i ∈ e.val ∧ i ∈ f.val) := by
    by_contra no
    have localEq (i : I) (e f : G.edgeSet) (he : i∈e.val) (hf : i∈f.val) :
        c e=c f := by
      by_contra ne
      exact no ⟨e,f,ne,i,he,hf⟩
    have fixedEdge (i j : I) (e f : G.edgeSet) (he : i∈e.val) (hf : j∈f.val) :
        c e=c f := by
      obtain ⟨w⟩ := hc i j
      induction w generalizing e with
      | nil => exact localEq _ _ _ he hf
      | @cons a b z ha w ih =>
        let g : G.edgeSet := ⟨s(a,b),ha⟩
        exact (localEq a e g he (by simp [g])).trans (ih g (by simp [g]) hf)
    have allzero (e : G.edgeSet) : removedTrees G p e ≡ 0 [MOD 4] := by
      obtain ⟨a,b,u,_,_⟩ := ends G p
      obtain ⟨i,j,r,_,_⟩ := ends G e
      exact (fixedEdge i a e p (by simp [r]) (by simp [u])).trans hp
    have hs : (∑ e, removedTrees G p e) % 4 = 0 :=
      Nat.ModEq.sum_zero (fun e _ => allzero e)
    rw [quartic_two_edge_deletion_sum G reg hc n v p,Nat.mul_mod,m] at hs
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨e,f,ne,adj⟩ := h
  have pe : p≠e := by
    rintro rfl
    exact ne (hp.trans (by simp [c,removedTrees,adj]))
  have pf : p≠f := by
    rintro rfl
    have k : ∃ i, i ∈ p.val ∧ i ∈ e.val := by
      obtain ⟨i,hi,hj⟩ := adj
      exact ⟨i,hj,hi⟩
    exact ne ((by simp [c,removedTrees,k] : c e=0).trans hp.symm)
  have ef : e≠f := fun a => ne (congrArg c a)
  have r : removedTrees G e f=0 := if_pos adj
  have d : (removedTrees G p e + removedTrees G p f + removedTrees G e f)%4=2 := by
    have he := even e
    have hf := even f
    unfold c at ne he hf
    omega
  have a := quartic_three_edge_parity G reg hc n p e f pe pf ef
  have b := quartic_three_edge_parity G reg hc n e f p ef pe.symm pf.symm
  have t := quartic_three_edge_parity G reg hc n f p e pf.symm ef.symm pe
  rw [removed_comm G e p,removed_comm G f p] at b
  rw [removed_comm G f p,removed_comm G f e] at t
  refine ⟨e,f,pe,pf,ef,adj,?_,?_,?_⟩ <;> rw [Nat.odd_iff] <;> omega

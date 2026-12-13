import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.CutEndGadgetConnectedCount
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA0
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA1
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA2
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA3
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA4
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA5
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA6
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertA7
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertB0
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertB1
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertB2
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderCertB3
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderTallyA
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionRemainderTallyB
import AFTD.Kb.Tcs.G

/-!
# cut_vertex_minimum_target_obstruction_remainder_counts

Topic: graphs   Node: e44e3983c516

Provenance: helper lemma. A test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1.

Removing either larger pendant-edge bundle, the count of connected induced sets through its original root is 11 smaller than the count through any leaf in the unique smallest bundle.
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem allA : chk 17 nbrA bitmapA 0 17=true :=
  (chk_join _ _ _ 0 16 (chk_join _ _ _ 0 15 (chk_join _ _ _ 0 14 cut_vertex_minimum_target_obstruction_remainder_cert_a_0 cut_vertex_minimum_target_obstruction_remainder_cert_a_1) (chk_join _ _ _ 32768 14 cut_vertex_minimum_target_obstruction_remainder_cert_a_2 cut_vertex_minimum_target_obstruction_remainder_cert_a_3)) (chk_join _ _ _ 65536 15 (chk_join _ _ _ 65536 14 cut_vertex_minimum_target_obstruction_remainder_cert_a_4 cut_vertex_minimum_target_obstruction_remainder_cert_a_5) (chk_join _ _ _ 98304 14 cut_vertex_minimum_target_obstruction_remainder_cert_a_6 cut_vertex_minimum_target_obstruction_remainder_cert_a_7)))
theorem is_connectedA (m : ℕ) (hm : m < 2^17) :
    (graphA.induce (decode 17 m : Set (Fin 17))).Connected ↔ bitmapA.testBit m=true :=
  classified 17 graphA nbrA (fun m => bitmapA.testBit m) (fun _ _ => Iff.rfl) (by decide +kernel)
    (fun m hm => chk_sound 17 nbrA bitmapA 0 17 allA m (Nat.zero_le _) (by simpa using hm)) m hm
theorem countA (v : ℕ) (hv : v < 17) (h : v = 2 ∨ (7 ≤ v ∧ v < 11)) :
    connected_vertex_subset_count_through graphA ⟨v,hv⟩ = if v = 2 then 9894 else 9905 := by
  rw [connected_mask_table_rooted_count 17 graphA bitmapA is_connectedA]
  have h' : v = 2 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_a.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_a.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_a.2.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_a.2.2.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_a.2.2.2.2
theorem allB : chk 16 nbrB bitmapB 0 16=true :=
  (chk_join _ _ _ 0 15 (chk_join _ _ _ 0 14 cut_vertex_minimum_target_obstruction_remainder_cert_b_0 cut_vertex_minimum_target_obstruction_remainder_cert_b_1) (chk_join _ _ _ 32768 14 cut_vertex_minimum_target_obstruction_remainder_cert_b_2 cut_vertex_minimum_target_obstruction_remainder_cert_b_3))
theorem is_connectedB (m : ℕ) (hm : m < 2^16) :
    (graphB.induce (decode 16 m : Set (Fin 16))).Connected ↔ bitmapB.testBit m=true :=
  classified 16 graphB nbrB (fun m => bitmapB.testBit m) (fun _ _ => Iff.rfl) (by decide +kernel)
    (fun m hm => chk_sound 16 nbrB bitmapB 0 16 allB m (Nat.zero_le _) (by simpa using hm)) m hm
theorem countB (v : ℕ) (hv : v < 16) (h : v = 4 ∨ (7 ≤ v ∧ v < 11)) :
    connected_vertex_subset_count_through graphB ⟨v,hv⟩ = if v = 4 then 5030 else 5041 := by
  rw [connected_mask_table_rooted_count 16 graphB bitmapB is_connectedB]
  have h' : v = 4 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_b.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_b.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_b.2.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_b.2.2.2.1
  · exact cut_vertex_minimum_target_obstruction_remainder_tally_b.2.2.2.2
def fA (i : ℕ) : ℕ := if i < 11 then i else i + 5
def gA (i : ℕ) : ℕ := if i < 11 then i else i - 5

abbrev SA : Set (Fin 22) := {v | ¬(11 ≤ v.val ∧ v.val < 16)}
abbrev SB : Set (Fin 22) := {v | ¬(16 ≤ v.val ∧ v.val < 22)}

def eA : Fin 17 ≃ SA where
  toFun i := ⟨⟨fA i.val, by unfold fA; split <;> omega⟩, by
    show ¬(11 ≤ fA i.val ∧ fA i.val < 16); unfold fA; split <;> omega⟩
  invFun v := ⟨gA v.val.val, by
    have h : ¬(11 ≤ v.val.val ∧ v.val.val < 16) := v.property
    have := v.val.isLt
    unfold gA; split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    show gA (fA i.val) = i.val
    unfold gA fA; split_ifs <;> omega
  right_inv v := by
    apply Subtype.ext; apply Fin.ext
    show fA (gA v.val.val) = v.val.val
    have h : ¬(11 ≤ v.val.val ∧ v.val.val < 16) := v.property
    unfold gA fA; split_ifs <;> omega

def eB : Fin 16 ≃ SB where
  toFun i := ⟨⟨i.val, by omega⟩, by show ¬(16 ≤ i.val ∧ i.val < 22); omega⟩
  invFun v := ⟨v.val.val, by
    have h : ¬(16 ≤ v.val.val ∧ v.val.val < 22) := v.property
    have := v.val.isLt
    omega⟩
  left_inv i := rfl
  right_inv v := rfl

theorem keyA : ∀ a b : Fin 17, (fA a.val ≠ fA b.val ∧ (rel (fA a.val) (fA b.val) ∨ rel (fA b.val) (fA a.val))) ↔
    (nbrA b).testBit a.val = true := by decide +kernel

theorem keyB : ∀ a b : Fin 16, (a.val ≠ b.val ∧ (rel a.val b.val ∨ rel b.val a.val)) ↔
    (nbrB b).testBit a.val = true := by decide +kernel

def isoA : graphA ≃g cut_vertex_minimum_target_obstruction_graph.induce SA where
  toEquiv := eA
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.induce_adj, adj_iff]
    exact keyA a b

def isoB : graphB ≃g cut_vertex_minimum_target_obstruction_graph.induce SB where
  toEquiv := eB
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.induce_adj, adj_iff]
    exact keyB a b

theorem countA' (z : Fin 22) (hz : ¬(11 ≤ z.val ∧ z.val < 16)) (h : z.val = 2 ∨ (7 ≤ z.val ∧ z.val < 11)) :
    connected_vertex_subset_count_through (cut_vertex_minimum_target_obstruction_graph.induce SA) ⟨z, hz⟩ =
      if z.val = 2 then 9894 else 9905 := by
  have hv : z.val < 17 := by omega
  have he : isoA ⟨z.val, hv⟩ = ⟨z, hz⟩ := by
    apply Subtype.ext; apply Fin.ext
    show fA z.val = z.val
    unfold fA; split <;> omega
  rw [← he, ← CycleCut1491.rooted_iso]
  exact countA z.val hv h

theorem countB' (z : Fin 22) (hz : ¬(16 ≤ z.val ∧ z.val < 22)) (h : z.val = 4 ∨ (7 ≤ z.val ∧ z.val < 11)) :
    connected_vertex_subset_count_through (cut_vertex_minimum_target_obstruction_graph.induce SB) ⟨z, hz⟩ =
      if z.val = 4 then 5030 else 5041 := by
  have hv : z.val < 16 := by omega
  have he : isoB ⟨z.val, hv⟩ = ⟨z, hz⟩ := rfl
  rw [← he, ← CycleCut1491.rooted_iso]
  exact countB z.val hv h
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_counts :
  connected_vertex_subset_count_through
    (cut_vertex_minimum_target_obstruction_graph.induce
      {v | ¬(11 ≤ v.val ∧ v.val < 16)}) ⟨(2 : Fin 22), by decide⟩ = 9894 ∧
  connected_vertex_subset_count_through
    (cut_vertex_minimum_target_obstruction_graph.induce
      {v | ¬(16 ≤ v.val ∧ v.val < 22)}) ⟨(4 : Fin 22), by decide⟩ = 5030 ∧
  ∀ (z : Fin 22) (hz : 7 ≤ z.val ∧ z.val < 11),
    connected_vertex_subset_count_through
      (cut_vertex_minimum_target_obstruction_graph.induce
        {v | ¬(11 ≤ v.val ∧ v.val < 16)}) ⟨z, by change ¬(11 ≤ z.val ∧ z.val < 16); omega⟩ = 9905 ∧
    connected_vertex_subset_count_through
      (cut_vertex_minimum_target_obstruction_graph.induce
        {v | ¬(16 ≤ v.val ∧ v.val < 22)}) ⟨z, by change ¬(16 ≤ z.val ∧ z.val < 22); omega⟩ = 5041 := by
  refine ⟨?_, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact RemCut1619.countA' 2 (by decide) (Or.inl rfl)
  · exact RemCut1619.countB' 4 (by decide) (Or.inl rfl)
  · have h := RemCut1619.countA' z (by omega) (Or.inr hz)
    rw [if_neg (by omega)] at h
    exact h
  · have h := RemCut1619.countB' z (by omega) (Or.inr hz)
    rw [if_neg (by omega)] at h
    exact h

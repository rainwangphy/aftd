import AFTD.Prelude
import AFTD.Kb.Tcs.ExpandedDesignFlagGraph
import AFTD.Kb.Tcs.GhzGraphVertexConnectivity
import AFTD.Kb.Tcs.ExpandedFlagPointCut
import AFTD.Kb.Tcs.ExpandedFlagDeleteLt
import AFTD.Kb.Tcs.SymmetricDesign

/-!
# op_3580_expanded_flag_connectivity

Topic: graphs   Node: de50eaeeeaf4

Provenance: original. Related work: arXiv:2612.17499, Section 6.5, Problem 4 asks for vertex connectivity. The degree formula is from Theorem 4.1. The proposed equality with the degree is the question in OP-3580.

Let P and B be finite types, with at least two points in P, and let D be a SymmetricDesign on P and B with block size k ≥ 3. For every integer K ≥ 1, the vertex connectivity of the K-expanded design flag graph equals k, and it equals k + K − 1 if and only if K = 1.
-/

theorem op_3580_expanded_flag_connectivity {P B : Type*} [Fintype P] [Fintype B] {k K : ℕ}
    (D : SymmetricDesign P B k) [Nontrivial P]
    (hk : 3 ≤ k) (hK : 1 ≤ K) :
    letI : DecidableRel D.inc := D.decInc
    ghz_graph_vertex_connectivity (expanded_design_flag_graph D K) = k ∧
      (ghz_graph_vertex_connectivity (expanded_design_flag_graph D K) = k + K - 1 ↔ K = 1) := by
  classical
  let _ : DecidableRel D.inc := D.decInc
  obtain ⟨T,hc,hd⟩ := expanded_flag_point_cut D hK
  have val : ghz_graph_vertex_connectivity (expanded_design_flag_graph D K) = k := by
    unfold ghz_graph_vertex_connectivity
    split_ifs with hg
    · exfalso
      apply hd
      rw [hg, SimpleGraph.induce_top]
      intro x y
      exact SimpleGraph.reachable_top
    · apply le_antisymm
      · exact Nat.sInf_le ⟨T,hd,hc.symm⟩
      · apply le_csInf
        · exact ⟨k,T,hd,hc.symm⟩
        · rintro n ⟨S,hs,rfl⟩
          exact le_of_not_gt (fun h => hs (expanded_flag_delete_lt D hK S h))
  exact ⟨val, by rw [val]; omega⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.IsBridgelessGraph

/-!
# op_2378_petersen_bridgeless

Topic: graphs   Node: 47310c5972c4

Provenance: helper lemma. step towards op_2378_partial_r_two

No edge of the witness graph is a bridge.
-/

def in1203b_E : Fin 15 → Sym2 (Fin 10) := ![s(0,1), s(0,4), s(0,5), s(1,2), s(1,6), s(2,3), s(2,7), s(3,4), s(3,8), s(4,9), s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)]

theorem in1203b_edges_idx : ∀ x ∈ op_2378_petersen_edges, ∃ i : Fin 15, in1203b_E i = x := by decide

theorem in1203b_adj (e : Sym2 (Fin 10)) (x y : Fin 10) :
    (op_2378_petersen_graph.deleteEdges {e}).Adj x y ↔
      (s(x, y) ∈ op_2378_petersen_edges ∧ x ≠ y) ∧ ¬ s(x, y) = e := by
  simp only [SimpleGraph.deleteEdges_adj, op_2378_petersen_graph, SimpleGraph.fromEdgeSet_adj,
    Finset.mem_coe, Set.mem_singleton_iff]

/-- The Petersen witness graph is bridgeless. -/
theorem op_2378_petersen_bridgeless : is_bridgeless_graph op_2378_petersen_graph := by
  intro e he
  rw [op_2378_petersen_graph_basic.1] at he
  obtain ⟨i, rfl⟩ := in1203b_edges_idx e he
  fin_cases i
  · show ¬ op_2378_petersen_graph.IsBridge s(0,1)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(0,1) 0 4).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,1) 4 9).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,1) 9 6).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,1) 6 1).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(0,4)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(0,4) 0 1).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,4) 1 2).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,4) 2 3).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,4) 3 4).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(0,5)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(0,5) 0 1).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,5) 1 2).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,5) 2 7).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(0,5) 7 5).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(1,2)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(1,2) 1 0).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,2) 0 4).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,2) 4 3).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,2) 3 2).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(1,6)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(1,6) 1 0).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,6) 0 4).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,6) 4 9).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(1,6) 9 6).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(2,3)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(2,3) 2 1).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,3) 1 0).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,3) 0 4).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,3) 4 3).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(2,7)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(2,7) 2 1).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,7) 1 0).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,7) 0 5).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(2,7) 5 7).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(3,4)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(3,4) 3 8).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,4) 8 5).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,4) 5 0).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,4) 0 4).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(3,8)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(3,8) 3 2).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,8) 2 1).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,8) 1 6).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(3,8) 6 8).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(4,9)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(4,9) 4 0).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(4,9) 0 1).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(4,9) 1 6).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(4,9) 6 9).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(5,7)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(5,7) 5 0).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,7) 0 1).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,7) 1 2).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,7) 2 7).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(5,8)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(5,8) 5 0).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,8) 0 1).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,8) 1 6).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(5,8) 6 8).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(6,8)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(6,8) 6 1).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,8) 1 0).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,8) 0 5).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,8) 5 8).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(6,9)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(6,9) 6 8).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,9) 8 3).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,9) 3 4).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(6,9) 4 9).2 (by decide))))
  · show ¬ op_2378_petersen_graph.IsBridge s(7,9)
    intro hb
    exact (SimpleGraph.isBridge_iff.1 hb) ((((SimpleGraph.Adj.reachable ((in1203b_adj s(7,9) 7 2).2 (by decide))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(7,9) 2 1).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(7,9) 1 6).2 (by decide)))).trans (SimpleGraph.Adj.reachable ((in1203b_adj s(7,9) 6 9).2 (by decide))))

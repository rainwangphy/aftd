import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_graph_sanity

Topic: graphs   Node: c6b85a230d57

Provenance: helper lemma. A test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1.

The first root is joined to its own leaves but not the second root’s leaves.
-/

theorem cut_vertex_minimum_target_obstruction_graph_sanity :
    cut_vertex_minimum_target_obstruction_graph.Adj 0 7 ∧
    ¬ cut_vertex_minimum_target_obstruction_graph.Adj 0 11 := by
  simp [cut_vertex_minimum_target_obstruction_graph, SimpleGraph.fromRel_adj]

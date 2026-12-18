import AFTD.Prelude
import AFTD.Kb.Tcs.FanoDesign
import AFTD.Kb.Tcs.Op3580ExpandedFlagConnectivity
import AFTD.Kb.Tcs.GhzGraphVertexConnectivity
import AFTD.Kb.Tcs.ExpandedDesignFlagGraph
import AFTD.Kb.Tcs.SymmetricDesign

/-!
# expanded_flag_order_two_counterexample

Topic: graphs   Node: fe1bbe2c798c

Provenance: helper lemma. Helper for OP-3580, vertex connectivity in arXiv:2612.17499 Section 6.5, Problem 4.

For the projective plane of order two and expansion size two the vertex connectivity differs from the degree 3 + 2 − 1.
-/

theorem expanded_flag_order_two_counterexample :
    letI : DecidableRel fanoDesign.inc := fanoDesign.decInc
    ghz_graph_vertex_connectivity (expanded_design_flag_graph fanoDesign 2) ≠ 3 + 2 - 1 := by
  exact mt (op_3580_expanded_flag_connectivity fanoDesign (by decide) (K := 2) (by decide)).2.mp (by decide)

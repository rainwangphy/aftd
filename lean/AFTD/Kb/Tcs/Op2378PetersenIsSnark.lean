import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.Op2378PetersenBridgeless
import AFTD.Kb.Tcs.Op2378PetersenNotThreeEdgeColorable
import AFTD.Kb.Tcs.IsSnark
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.Tcs.Op2378PetersenGraph

/-!
# op_2378_petersen_is_snark

Topic: graphs   Node: 27d469d8d869

Provenance: helper lemma. step towards op_2378_partial_r_two

The witness graph is a snark.
-/

/-- The Petersen witness graph is a snark: cubic, bridgeless, not 3-edge-colourable. -/
theorem op_2378_petersen_is_snark : is_snark op_2378_petersen_graph := ⟨op_2378_petersen_graph_basic.2.2, op_2378_petersen_bridgeless, op_2378_petersen_not_three_edge_colorable⟩

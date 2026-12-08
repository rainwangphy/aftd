import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedTwoEdgeConnected
import AFTD.Kb.Tcs.BidirectedThreeEdgeConnected
import AFTD.Kb.Tcs.BidirectedCutSize

/-!
# bidirected_two_edge_connected_of_three_edge_connected

Topic: graphs   Node: 1636abdcc83e

Provenance: helper lemma. folklore

Every 3-edge-connected bidirected multigraph with finitely many edges is 2-edge-connected.
-/

/-- Every 3-edge-connected multigraph is 2-edge-connected. -/
theorem bidirected_two_edge_connected_of_three_edge_connected {V E : Type*} [Fintype E] (G : BidirectedMultigraph V E) (h : bidirected_three_edge_connected G) : bidirected_two_edge_connected G := by
  intro Y hne hnu
  have := h Y hne hnu
  omega

import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedCutSize

/-!
# bidirected_two_edge_connected

Topic: graphs   Node: fadccce635c7

Provenance: formalization of a published result. Source: arXiv:2612.06685

A bidirected multigraph G is 2-edge-connected if every non-empty proper subset Y : Set V of vertices has cut size at least 2.
-/

/-- A bidirected multigraph is 2-edge-connected (bridgeless) if every non-empty proper vertex subset has cut size at least 2. -/
def bidirected_two_edge_connected {V E : Type*} [Fintype E] (G : BidirectedMultigraph V E) : Prop := ∀ Y : Set V, Y.Nonempty → Y ≠ Set.univ → 2 ≤ bidirected_cut_size G Y

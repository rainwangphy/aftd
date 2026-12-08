import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedCutSize

/-!
# bidirected_three_edge_connected

Topic: graphs   Node: c2cf2bb656f4

Provenance: formalization of a published result. Source: arXiv:2612.06685

A bidirected multigraph G is 3-edge-connected if every non-empty proper subset Y : Set V of vertices has cut size at least 3.
-/

/-- A bidirected multigraph is 3-edge-connected if every non-empty proper vertex subset has cut size at least 3. -/
def bidirected_three_edge_connected {V E : Type*} [Fintype E] (G : BidirectedMultigraph V E) : Prop := ∀ Y : Set V, Y.Nonempty → Y ≠ Set.univ → 3 ≤ bidirected_cut_size G Y

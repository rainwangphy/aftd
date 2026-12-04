import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CycleGraphConnectedVertexSubsetCount

/-!
# cycle_graph_rooted_connected_vertex_subset_count

Topic: graphs   Node: 17036c9ba6e2

Provenance: helper lemma. Path and cycle connected-set counts for the bead decomposition toward arXiv:2612.00029, Conjecture 1.

A cycle of order n≥2 has 1+n(n−1)/2 connected induced sets through any specified root.
-/

theorem cycle_graph_rooted_connected_vertex_subset_count (n : ℕ) (hn : 2 ≤ n) (v : Fin n) :
    connected_vertex_subset_count_through (SimpleGraph.cycleGraph n) v = 1+n*(n-1)/2 := by exact CycleCut1491.rooted n hn v

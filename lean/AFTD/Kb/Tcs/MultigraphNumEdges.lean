import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_num_edges

Topic: graphs   Node: 535680dcea7a

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

The number of edges of a finite multigraph G is half the sum of edge multiplicities over all pairs of vertices.
-/

/-- The number of edges in a finite multigraph. -/
def multigraph_num_edges {V : Type*} [Fintype V] (G : Multigraph V) : ℕ := (∑ u : V, ∑ v : V, G.mult u v) / 2

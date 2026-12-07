import AFTD.Prelude

/-!
# vertex_transmission

Topic: graphs   Node: 9bdd3bcd80ce

Provenance: formalization of a published result. Source: arXiv:2612.03860 Section 1

For a simple graph G on a finite vertex type V and a vertex v in V, the vertex transmission of v in G is the sum of the graph distances from v to all vertices u in V, valued in the real numbers.
-/

/-- The transmission of a vertex in a finite simple graph is the sum of shortest-path distances to all vertices. -/
noncomputable def vertex_transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ := ∑ u : V, (G.dist v u : ℝ)

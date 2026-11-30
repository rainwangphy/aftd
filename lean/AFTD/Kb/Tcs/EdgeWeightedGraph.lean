import AFTD.Prelude

/-!
# EdgeWeightedGraph

Topic: approximation   Node: f70903fddbe7

Provenance: formalization of a published result. Source: arXiv:2611.30875 Section 2

For an arbitrary vertex type V, an edge-weighted graph is represented by a structure EdgeWeightedGraph V with a shortest-path metric dist : V → V → ℝ on pairs of ambient vertices, a function inducedDist : Set V → V → V → ℝ giving distances in induced subgraphs on ambient vertices, and an axiom dist_le_inducedDist asserting that for every subset C of V and all vertices u, v in V with u in C and v in C, dist u v ≤ inducedDist C u v.
-/

/-- An edge-weighted graph represented by its shortest-path metric and induced subgraph distances on ambient vertices. -/
structure EdgeWeightedGraph (V : Type*) where
  dist : V → V → ℝ
  inducedDist : Set V → V → V → ℝ
  dist_le_inducedDist : ∀ (C : Set V) (u v : V), u ∈ C → v ∈ C → dist u v ≤ inducedDist C u v

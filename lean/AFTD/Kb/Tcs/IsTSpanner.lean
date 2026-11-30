import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph

/-!
# is_t_spanner

Topic: approximation   Node: ae54b3a6e88e

Provenance: formalization of a published result. Source: arXiv:2611.30875 Section 4

For an edge-weighted graph G and a subgraph G_t on the same vertex type V, is_t_spanner G_t G t asserts that for all u, v in V, G.dist u v ≤ G_t.dist u v and G_t.dist u v ≤ t * G.dist u v, and for every subset C of V and vertices u, v in C, G.inducedDist C u v ≤ G_t.inducedDist C u v.
-/

/-- A subgraph G_t is a t-spanner of G if distances in G_t stretch distances in G by at most t and paths in G_t exist in G. -/
def is_t_spanner {V : Type*} (G_t G : EdgeWeightedGraph V) (t : ℝ) : Prop :=
  (∀ u v, G.dist u v ≤ G_t.dist u v) ∧
  (∀ u v, G_t.dist u v ≤ t * G.dist u v) ∧
  (∀ C u v, u ∈ C → v ∈ C → G.inducedDist C u v ≤ G_t.inducedDist C u v)

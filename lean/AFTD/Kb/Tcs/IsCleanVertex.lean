import AFTD.Prelude

/-!
# is_clean_vertex

Topic: graphs   Node: 335fe8365d1e

Provenance: formalization of a published result. Source: arXiv:2611.37533 Section 2

A vertex v in a simple graph G is clean with respect to a matching M if v is saturated by M and has no neighbors outside M.
-/

/-- A vertex v in G is clean with respect to a matching M if v is saturated by M and has no neighbors outside M.verts. -/
def is_clean_vertex {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (v : V) : Prop := v ∈ M.verts ∧ ∀ u, u ∉ M.verts → ¬ G.Adj v u

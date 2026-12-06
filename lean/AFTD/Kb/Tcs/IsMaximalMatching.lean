import AFTD.Prelude

/-!
# is_maximal_matching

Topic: graphs   Node: 0cd2276b5c9e

Provenance: formalization of a published result. Source: arXiv:2611.37533 Section 1

A subgraph M of a simple graph G is a maximal matching if M is a matching and its vertex set is a vertex cover of G (so no edge of G can be added to M).
-/

/-- A subgraph M of a simple graph G is a maximal matching if M is a matching and M.verts is a vertex cover of G. -/
def is_maximal_matching {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) : Prop := M.IsMatching ∧ G.IsVertexCover M.verts

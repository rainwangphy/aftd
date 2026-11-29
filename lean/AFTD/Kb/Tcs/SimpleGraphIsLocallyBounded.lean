import AFTD.Prelude

/-!
# simple_graph_is_locally_bounded

Topic: graphs   Node: a33125fcc94a

Provenance: formalization of a published result. Source: arXiv:2611.29111, Section 1

Given a finite vertex type V with decidable equality and a simple graph G on V with decidable adjacency, an edge-coloring c : G.edgeSet → ℕ is locally bounded if for all adjacent vertices u and v, the edge uv is assigned a color at most max(d_G(u), d_G(v)) + 1.
-/

/-- An edge-coloring is locally bounded if each edge uv has color at most max(deg(u), deg(v)) + 1. -/
def simple_graph_is_locally_bounded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.edgeSet → ℕ) : Prop := ∀ (u v : V) (h : G.Adj u v), c ⟨s(u, v), h⟩ ≤ max (G.degree u) (G.degree v) + 1

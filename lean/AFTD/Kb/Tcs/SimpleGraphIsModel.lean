import AFTD.Prelude

/-!
# simple_graph_is_model

Topic: graphs   Node: 74e2796e1c51

Provenance: formalization of a published result. Source: arXiv:2612.37394, Section 1; Diestel, Graph Theory (5th ed.), Section 1.7

A model of a graph H in a graph G is a family of pairwise disjoint, connected subsets B u of V(G) indexed by u in V(H) such that whenever u and v are adjacent in H, there is an edge in G between B u and B v.
-/

/-- A model of a simple graph H in G is a family of disjoint connected branch sets in G indexed by V(H) preserving adjacencies. -/
def simple_graph_is_model {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) (B : U → Set V) : Prop := (∀ u, (G.induce (B u)).Connected) ∧
  (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
  (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

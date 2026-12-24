import AFTD.Prelude

/-!
# simple_graph_has_no_proper_self_model

Topic: graphs   Node: baa502fc2dc3

Provenance: formalization of a published result. Source: arXiv:2612.37394, Section 1 and Section 4; Diestel, Graph Theory (5th ed.), Section 1.7

A graph G has no proper self-model if every model of G in G arises from an automorphism phi of G, that is, every branch set B v is the singleton {phi(v)}.
-/

/-- A simple graph has no proper self-model if every model of G in G is given by singletons from an automorphism of G. -/
def simple_graph_has_no_proper_self_model {V : Type*} (G : SimpleGraph V) : Prop := ∀ B : V → Set V,
    (∀ u, (G.induce (B u)).Connected) →
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) →
    (∀ u v, G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) →
    ∃ φ : G ≃g G, ∀ v, B v = {φ v}

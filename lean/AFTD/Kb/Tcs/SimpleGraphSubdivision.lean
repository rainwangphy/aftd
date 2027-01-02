import AFTD.Prelude

/-!
# simple_graph_subdivision

Topic: graphs   Node: 6f6ab07038a0

Provenance: formalization of a published result. Source: arXiv:2612.49979 Section 1

For any simple graph G, its subdivision graph is the bipartite simple graph on the disjoint union of V(G) and E(G) whose edges connect each original vertex v ∈ V(G) to each edge vertex e ∈ E(G) containing v.
-/

/-- The subdivision graph of a simple graph G on V(G) ⊕ E(G). -/
def simple_graph_subdivision {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (Sum V G.edgeSet) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr e => u ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl u => u ∈ (e : Sym2 V)
    | _, _ => False
  symm := ⟨by
    rintro (u | e) (v | e') h
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    rintro (u | e) h
    · contradiction
    · contradiction⟩

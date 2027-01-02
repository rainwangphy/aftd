import AFTD.Prelude

/-!
# subdivision_graph

Topic: graphs   Node: f5032f5db95f

Provenance: formalization of a published result. Source: arXiv:2612.49979, Section 1

The subdivision graph S_G of a simple graph G has vertex set V(G) ⊕ E(G), where an original vertex v and an edge vertex e are adjacent if and only if v is incident to e in G, and there are no edges between two original vertices or between two edge vertices.
-/

/-- The 1-subdivision graph of a simple graph G on vertices V ⊕ G.edgeSet. -/
def subdivision_graph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Sum V G.edgeSet) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl a, Sum.inr e => a ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl b => b ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | e₁) (b | e₂) h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | e) h
    · exact h
    · exact h⟩

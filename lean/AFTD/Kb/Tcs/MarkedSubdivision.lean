import AFTD.Prelude

/-!
# marked_subdivision

Topic: graphs   Node: c818dc744b4c

Provenance: formalization of a published result. Source: arXiv:2612.24884

The marked subdivision graph of a simple graph H with marked distinct vertices u and v has vertex set V(H) ⊕ E(H), with edges between u and v, and between each original vertex and the subdivision vertices of its incident edges.
-/

/-- The marked subdivision of graph H at vertices u and v, subdividing each edge and adding the direct edge uv. -/
def marked_subdivision {V : Type*} (H : SimpleGraph V) (u v : V) (hne : u ≠ v) :
    SimpleGraph (Sum V H.edgeSet) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    | Sum.inl a, Sum.inr e => a ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl b => b ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | e₁) (b | e₂) h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | e) h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne rfl
    · exact h⟩

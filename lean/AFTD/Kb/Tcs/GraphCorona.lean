import AFTD.Prelude

/-!
# graph_corona

Topic: combinatorics   Node: 6da920b20b16

Provenance: formalization of a published result. Source: arXiv:2612.26438, Section 1

The corona product G ∘ H of two simple graphs G and H is the graph with vertex set V(G) ⊕ (V(G) × V(H)) obtained by joining each vertex v of G to every vertex of a private copy of H associated with v.
-/

/-- The corona product G ∘ H of two simple graphs. -/
def graph_corona {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ (V × W)) := {
  Adj := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (v, _) => u = v
    | Sum.inr (u, _), Sum.inl v => u = v
    | Sum.inr (u1, w1), Sum.inr (u2, w2) => u1 = u2 ∧ H.Adj w1 w2
  symm := ⟨by
    rintro (u | ⟨u1, w1⟩) (v | ⟨v1, w2⟩) h
    · exact G.adj_symm h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, H.adj_symm h.2⟩⟩
  loopless := ⟨by
    rintro (u | ⟨u1, w1⟩) h
    · exact G.irrefl h
    · exact H.irrefl h.2⟩
}

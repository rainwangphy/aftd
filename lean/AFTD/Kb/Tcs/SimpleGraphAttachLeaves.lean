import AFTD.Prelude

/-!
# simple_graph_attach_leaves

Topic: graphs   Node: 6a1d7d2d093d

Provenance: formalization of a published result. Source: arXiv:2612.37394, Section 4

Given a simple graph G on vertex type V and a function c : V → ℕ, the graph obtained by attaching c(v) leaves at each vertex v has vertex set V ⊕ (Σ v, Fin (c v)), preserving edges of G on V and adding an edge between each v and its c(v) leaves.
-/

/-- The graph obtained from G by attaching c(v) new leaves to each vertex v. -/
def simple_graph_attach_leaves {V : Type*} (G : SimpleGraph V) (c : V → ℕ) :
    SimpleGraph (V ⊕ (Σ v : V, Fin (c v))) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr ⟨v, _⟩ => u = v
    | Sum.inr ⟨v, _⟩, Sum.inl u => v = u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with u | ⟨v, i⟩ <;> rcases y with u' | ⟨v', i'⟩
    · exact G.adj_symm h
    · exact h.symm
    · exact h.symm
    · contradiction⟩
  loopless := ⟨by
    intro x h
    rcases x with u | ⟨v, i⟩
    · exact G.irrefl h
    · contradiction⟩

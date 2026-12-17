import AFTD.Prelude

/-!
# graph_edge_expansion

Topic: graphs   Node: d83b37652f05

Provenance: formalization of a published result. Source: arXiv:2612.24884, Definition 1.3

For a simple graph G and vertices u, v, the edge-expansion graph expa(G, (u, v)) is the simple graph on V ⊕ Fin 2 obtained by replacing the edge between u and v with the path u - 0 - 1 - v through two new vertices 0, 1 : Fin 2.
-/

/-- The edge-expansion of a graph along an edge replaces the edge with a 3-edge path through two new vertices. -/
def graph_edge_expansion {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (Sum V (Fin 2)) := {
  Adj := fun x y => match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
    | Sum.inl a, Sum.inr 0 => a = u
    | Sum.inr 0, Sum.inl a => a = u
    | Sum.inl a, Sum.inr 1 => a = v
    | Sum.inr 1, Sum.inl a => a = v
    | Sum.inr 0, Sum.inr 1 => True
    | Sum.inr 1, Sum.inr 0 => True
    | _, _ => False
  symm := ⟨by
    intro x y h
    rcases x with a | j <;> rcases y with b | k
    · rcases h with ⟨hadj, hnot⟩
      refine ⟨hadj.symm, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
      · exact hnot (Or.inl ⟨rfl, rfl⟩)
    · fin_cases k <;> exact h
    · fin_cases j <;> exact h
    · fin_cases j <;> fin_cases k <;> trivial⟩
  loopless := ⟨by
    intro x h
    rcases x with a | j
    · exact G.irrefl h.1
    · fin_cases j <;> trivial⟩
}

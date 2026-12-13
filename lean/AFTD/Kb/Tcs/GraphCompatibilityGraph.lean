import AFTD.Prelude

/-!
# graph_compatibility_graph

Topic: graphs   Node: 815a0a05abf3

Provenance: formalization of a published result. Source: arXiv:2612.09046 Section 1, p. 2

The compatibility graph of a simple graph G has vertices corresponding to the edges of G, with two edges adjacent if and only if they form a 2-edge induced matching in G.
-/

/-- The compatibility graph of a simple graph G, whose vertices are the edges of G and edges correspond to 2-edge induced matchings. -/
def graph_compatibility_graph {V : Type*} (G : SimpleGraph V) : SimpleGraph G.edgeSet := {
  Adj := fun e₁ e₂ => ∀ x ∈ e₁.val, ∀ y ∈ e₂.val, x ≠ y ∧ ¬ G.Adj x y
  symm := ⟨fun e₁ e₂ h x hx y hy => by
    have ⟨hne, hadj⟩ := h y hy x hx
    exact ⟨hne.symm, fun h => hadj (G.adj_symm h)⟩⟩
  loopless := ⟨fun ⟨e, he⟩ h => by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hu : u ∈ s(u, v) := by simp
      exact (h u hu u hu).1 rfl⟩
}

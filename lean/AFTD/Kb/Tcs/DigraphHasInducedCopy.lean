import AFTD.Prelude

/-!
# digraph_has_induced_copy

Topic: graphs   Node: 4d702c916411

Provenance: formalization of a published result. Source: arXiv:2612.11938

A directed graph D contains an induced copy of a directed graph H if there is an injective map from the vertices of H to the vertices of D that preserves and reflects adjacency.
-/

/-- Predicate asserting that digraph D contains an induced copy of digraph H. -/
def digraph_has_induced_copy {U V : Type*} (H : Digraph U) (D : Digraph V) : Prop := ∃ f : U ↪ V, ∀ u₁ u₂ : U, D.Adj (f u₁) (f u₂) ↔ H.Adj u₁ u₂

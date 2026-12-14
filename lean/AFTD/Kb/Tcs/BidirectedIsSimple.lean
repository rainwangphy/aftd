import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_is_simple

Topic: graphs   Node: 3ea56b5e4d78

Provenance: original. Related work: OP-3587

A bidirected multigraph is simple if each edge connects two distinct vertices and no two distinct edges share the same unordered pair of endpoints.
-/

/-- A bidirected multigraph is simple if it has no loops and no parallel edges. -/
def bidirected_is_simple {V E : Type*} (G : BidirectedMultigraph V E) : Prop :=
  (∀ e : E, G.src e ≠ G.tgt e) ∧
  (∀ e₁ e₂ : E, s(G.src e₁, G.tgt e₁) = s(G.src e₂, G.tgt e₂) → e₁ = e₂)

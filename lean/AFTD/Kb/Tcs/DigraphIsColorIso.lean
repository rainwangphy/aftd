import AFTD.Prelude

/-!
# digraph_is_color_iso

Topic: graphs   Node: 6464adc3020c

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 1

Two totally colored digraphs (D_1, χV_1, χE_1) and (D_2, χV_2, χE_2) are color-isomorphic if there exists a digraph isomorphism preserving vertex and arc colors.
-/

/-- Color-isomorphism of totally colored digraphs -/
def digraph_is_color_iso {V W C : Type*} (D₁ : Digraph V) (χV₁ : V → C) (χE₁ : V → V → C) (D₂ : Digraph W) (χV₂ : W → C) (χE₂ : W → W → C) : Prop := ∃ f : V ≃ W,
    (∀ u v, D₂.Adj (f u) (f v) ↔ D₁.Adj u v) ∧
    (∀ v, χV₂ (f v) = χV₁ v) ∧
    (∀ u v, D₁.Adj u v → χE₂ (f u) (f v) = χE₁ u v)

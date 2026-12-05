import AFTD.Prelude

/-!
# totally_colored_is_color_iso

Topic: graphs   Node: 5fdd3d293655

Provenance: formalization of a published result. Source: scout/2612-05704-totally-colored-f-varphi-irregular-graphs.md:98

Two totally colored graphs (F, φ) and (H, ψ) are color-isomorphic if there exists a graph isomorphism f from F to H that preserves both vertex colors and edge colors.
-/

/-- Color isomorphism between two totally colored simple graphs. -/
def totally_colored_is_color_iso {W X C : Type*} (F : SimpleGraph W) (φ : W ⊕ F.edgeSet → C)
    (H : SimpleGraph X) (ψ : X ⊕ H.edgeSet → C) : Prop := ∃ f : F ≃g H,
    (∀ w : W, ψ (Sum.inl (f w)) = φ (Sum.inl w)) ∧
    (∀ e : F.edgeSet, ψ (Sum.inr (f.mapEdgeSet e)) = φ (Sum.inr e))

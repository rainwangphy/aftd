import AFTD.Prelude
import AFTD.Kb.Tcs.ColoredClique

/-!
# colored_clique_appears_in

Topic: combinatorics   Node: b5b7392bb530

Provenance: formalization of a published result. Source: arXiv:2612.04750, Section 2

A colored graph contains a colored clique pattern B if there is an injection from Fin B.order into the vertex set preserving adjacency and edge colors.
-/

/-- Predicate that an edge-colored graph contains an isomorphic copy of a colored clique pattern. -/
def colored_clique_appears_in {V C_B : Type*} (B : ColoredClique C_B)
    (G : SimpleGraph V) (χ : G.EdgeLabeling C_B) : Prop :=
  ∃ (f : Fin B.order ↪ V),
    ∀ (x y : Fin B.order) (hxy : x ≠ y),
      ∃ (hG : G.Adj (f x) (f y)),
        χ ⟨s(f x, f y), hG⟩ = B.coloring ⟨s(x, y), hxy⟩

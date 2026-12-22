import AFTD.Prelude
import AFTD.Kb.Tcs.MonoColorSubgraph

/-!
# three_graph_ramsey_property

Topic: combinatorics   Node: 3640def336d8

Provenance: formalization of a published result. Source: arXiv:2612.29928, Section 1

For simple graphs G₁, G₂, G₃ on vertex types V₁, V₂, V₃ and a natural number N, three_graph_ramsey_property G₁ G₂ G₃ N asserts that every 3-edge-coloring of the complete graph on Fin N contains a monochromatic copy of G₁ in color 0, a copy of G₂ in color 1, or a copy of G₃ in color 2.
-/

/-- Three-color Ramsey property: every 3-coloring of K_N has G_1 in color 0, G_2 in color 1, or G_3 in color 2. -/
def three_graph_ramsey_property {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (N : ℕ) : Prop :=
  ∀ c : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 3,
    G₁.IsContained (mono_color_subgraph ⊤ c 0) ∨
    G₂.IsContained (mono_color_subgraph ⊤ c 1) ∨
    G₃.IsContained (mono_color_subgraph ⊤ c 2)

import AFTD.Prelude
import AFTD.Kb.Tcs.Cube10ReferenceColoring
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeFft
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeTtt
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeFff
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeTff
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeFtf
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeFtt
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeTft
import AFTD.Kb.Tcs.Cube10ReferenceNoBoxfreeLayerCubeTtf

/-!
# cube10_reference_no_boxfree_layer

Topic: combinatorics   Node: 2b83d2720fb7

Provenance: helper lemma. Fixed-witness extension experiment 44037, independently checked by two solvers in 44038; related to OP-1866.

No binary 10 by 10 layer can be appended to the displayed 10-cube coloring without creating a monochromatic box.
-/

theorem cube10_reference_no_boxfree_layer :
    ∀ g : Fin 10 → Fin 10 → Bool,
      ∃ z y₀ y₁ x₀ x₁ : Fin 10,
        y₀ < y₁ ∧ x₀ < x₁ ∧
        cube10_reference_coloring z y₀ x₀ = cube10_reference_coloring z y₀ x₁ ∧
        cube10_reference_coloring z y₀ x₀ = cube10_reference_coloring z y₁ x₀ ∧
        cube10_reference_coloring z y₀ x₀ = cube10_reference_coloring z y₁ x₁ ∧
        cube10_reference_coloring z y₀ x₀ = g y₀ x₀ ∧
        cube10_reference_coloring z y₀ x₀ = g y₀ x₁ ∧
        cube10_reference_coloring z y₀ x₀ = g y₁ x₀ ∧
        cube10_reference_coloring z y₀ x₀ = g y₁ x₁ := by
  intro g
  cases h1 : g 0 4 <;> cases h2 : g 0 7 <;> cases h3 : g 5 5
  · exact cube10_reference_no_boxfree_layer_cube_fff g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_fft g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_ftf g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_ftt g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_tff g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_tft g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_ttf g h1 h2 h3
  · exact cube10_reference_no_boxfree_layer_cube_ttt g h1 h2 h3

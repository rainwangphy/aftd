import AFTD.Prelude
import AFTD.Kb.Tcs.GridFiveSevenMinimumRepresentative
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.BoxPattern

/-!
# grid_five_seven_representatives_eight_rectangles

Topic: combinatorics   Node: dac10fd386bf

Provenance: helper lemma. OP-1867: minimum-layer representatives computed in experiment 43983; arXiv:2611.19635 section 6.

Each of the six displayed representative layers has exactly eight monochromatic rectangles.
-/

theorem grid_five_seven_representatives_eight_rectangles : ∀ i : Fin 6, (layer_mono (fun x y (_ : Fin 1) => grid_five_seven_minimum_representative i x y) 0).card = 8 := by
  decide

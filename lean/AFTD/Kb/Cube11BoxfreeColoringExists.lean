import AFTD.Prelude
import AFTD.Kb.Cube11CyclicBoxfreeColoring
import AFTD.Kb.Cube11CyclicColoringHasNoBox
import AFTD.Kb.Tcs.Cube11MonochromaticBoxCount

/-!
# cube11_boxfree_coloring_exists

Topic: tcs   Node: bfc94f511aa7

Provenance: original. Related work: Related to arXiv:2611.19635, Problem 1; cyclic construction discovered in experiment 44052 and checked independently in 44056 and 44058.

There exists a binary coloring of the eleven by eleven by eleven grid containing no monochromatic axis-parallel boxes.
-/

theorem cube11_boxfree_coloring_exists : ∃ f : Fin 11 → Fin 11 → Fin 11 → Bool, cube11_monochromatic_box_count f = 0 := by
  exact ⟨cube11_cyclic_boxfree_coloring, cube11_cyclic_coloring_has_no_box⟩

import AFTD.Prelude
import AFTD.Kb.Cube11CyclicBoxfreeColoring
import AFTD.Kb.Cube11CyclicColoringHasNoBox
import AFTD.Kb.Tcs.Cube11MonochromaticBoxCount

/-!
# cube11_minimum_monochromatic_boxes_false

Topic: tcs   Node: 556a34785b56

Provenance: original. Related work: Refutation of the lower-bound conjecture in arXiv:2611.19635, Problem 1, via the cyclic eleven-cube coloring of experiments 44052, 44056 and 44058.

The claim that every binary eleven-cube coloring has at least eight monochromatic boxes and some has exactly eight is false.
-/

theorem cube11_minimum_monochromatic_boxes_false :
    ¬ ((∀ f : Fin 11 → Fin 11 → Fin 11 → Bool, 8 ≤ cube11_monochromatic_box_count f) ∧
       (∃ f : Fin 11 → Fin 11 → Fin 11 → Bool, cube11_monochromatic_box_count f = 8)) := by
  intro h
  have hb := h.1 cube11_cyclic_boxfree_coloring
  rw [cube11_cyclic_coloring_has_no_box] at hb
  omega

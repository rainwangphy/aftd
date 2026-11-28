import AFTD.Prelude
import AFTD.Kb.Cube11CyclicBoxfreeColoring
import AFTD.Kb.Cube11CyclicColoringHasNoBox
import AFTD.Kb.Tcs.Cube11MonochromaticBoxCount

/-!
# cube11_has_monochromatic_box_false

Topic: tcs   Node: 3af5b27efd8d

Provenance: helper lemma. Counterexample to the weaker box-existence bottleneck for OP-1866, via experiments 44052, 44056 and 44058.

It is false that every binary eleven-cube coloring has a monochromatic axis-parallel box.
-/

theorem cube11_has_monochromatic_box_false : ¬ (∀ f : Fin 11 → Fin 11 → Fin 11 → Bool, 1 ≤ cube11_monochromatic_box_count f) := by
  intro h
  have hb := h cube11_cyclic_boxfree_coloring
  rw [cube11_cyclic_coloring_has_no_box] at hb
  omega

import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterParallel
import AFTD.Kb.Physics.DvRepeaterMap

/-!
# dv_repeater_map_true_sq

Topic: quantum_mechanics   Node: 41934e49d049

Provenance: helper lemma. OP-3628

For any repeater width k and real number r, if r is a fixed point of dv_repeater_map k false, then r^2 is a fixed point of dv_repeater_map k true.
-/

/-- If r is a fixed point of the false repeater map, then r^2 is a fixed point of the true repeater map. -/
lemma dv_repeater_map_true_sq (k : ℕ) (r : ℝ) (hr : dv_repeater_map k false r = r) : dv_repeater_map k true (r ^ 2) = r ^ 2 := by
  dsimp [dv_repeater_map] at hr ⊢
  rw [hr]

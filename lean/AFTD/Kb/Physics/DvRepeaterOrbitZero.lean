import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterOrbit
import AFTD.Kb.GameTheoryEconomics.Bz3BoolImp

/-!
# dv_repeater_orbit_zero

Topic: quantum_mechanics   Node: a3c12baf268e

Provenance: helper lemma. OP-3628

The repeater orbit at step 0 is equal to the initial concurrence c.
-/

/-- The repeater orbit at step 0 is equal to the initial concurrence. -/
lemma dv_repeater_orbit_zero (k : ℕ) (w : ℕ → Bool) (c : ℝ) : dv_repeater_orbit k w c 0 = c := by first | exact bz3_bool_imp | (apply bz3_bool_imp <;> assumption) | (apply bz3_bool_imp <;> simp_all) | simpa using bz3_bool_imp | (simp only [dv_repeater_orbit] at *; first | exact bz3_bool_imp | (apply bz3_bool_imp <;> assumption) | (apply bz3_bool_imp <;> simp_all) | simpa using bz3_bool_imp)

import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterOrbit
import AFTD.Kb.Physics.DvRepeaterMap
import AFTD.Kb.Physics.DvRepeaterOrbitZero

/-!
# dv_repeater_orbit_succ

Topic: quantum_mechanics   Node: e21459592647

Provenance: helper lemma. step towards dv_diamond_unique_schedule_conjecture

For repeater width k, schedule w, concurrence c, and step n, the repeater orbit at step n + 1 equals dv_repeater_map k (w n) (dv_repeater_orbit k w c n).
-/

/-- One-step recurrence for the repeater orbit: the state at step n + 1 is the repeater map evaluated on the schedule symbol w n and the state at step n. -/
theorem dv_repeater_orbit_succ (k : ℕ) (w : ℕ → Bool) (c : ℝ) (n : ℕ) :
    dv_repeater_orbit k w c (n + 1) = dv_repeater_map k (w n) (dv_repeater_orbit k w c n) := by first | exact dv_repeater_orbit_zero | (apply dv_repeater_orbit_zero <;> assumption) | (apply dv_repeater_orbit_zero <;> simp_all) | simpa using dv_repeater_orbit_zero | (simp only [dv_repeater_map, dv_repeater_orbit] at *; first | exact dv_repeater_orbit_zero | (apply dv_repeater_orbit_zero <;> assumption) | (apply dv_repeater_orbit_zero <;> simp_all) | simpa using dv_repeater_orbit_zero)

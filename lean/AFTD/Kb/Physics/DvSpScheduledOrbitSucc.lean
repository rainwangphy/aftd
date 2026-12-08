import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpScheduledOrbitZero
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_scheduled_orbit_succ

Topic: quantum_mechanics   Node: 821fa7faaf70

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

The scheduled orbit at depth n+1 is the n-th motif map applied to the orbit at depth n.
-/

/-- Recursion step of the scheduled orbit. -/
theorem dv_sp_scheduled_orbit_succ (H : ℕ → SeriesParallelTree) (c : ℝ) (n : ℕ) :
    dv_sp_scheduled_orbit H c (n + 1) = dv_sp_concurrence_eval (H n) (dv_sp_scheduled_orbit H c n) := by first | exact dv_sp_scheduled_orbit_zero | (apply dv_sp_scheduled_orbit_zero <;> assumption) | (apply dv_sp_scheduled_orbit_zero <;> simp_all) | simpa using dv_sp_scheduled_orbit_zero | (simp only [SeriesParallelTree, dv_sp_concurrence_eval, dv_sp_scheduled_orbit] at *; first | exact dv_sp_scheduled_orbit_zero | (apply dv_sp_scheduled_orbit_zero <;> assumption) | (apply dv_sp_scheduled_orbit_zero <;> simp_all) | simpa using dv_sp_scheduled_orbit_zero)

import AFTD.Prelude
import AFTD.Kb.Physics.DvDiamondUniqueSchedules
import AFTD.Kb.Physics.DvRepeaterThreshold

/-!
# dv_diamond_unique_dim

Topic: quantum_mechanics   Node: 6cc9f82a75d5

Provenance: formalization of a published result. Source: OP-3628

For repeater width k : ℕ, dv_diamond_unique_dim k is the ENNReal.toReal value of the Hausdorff dimension dimH of the image set dv_repeater_threshold k '' dv_diamond_unique_schedules k.
-/

/-- Hausdorff dimension D_k of the set of critical thresholds of unique schedules U_k. -/
noncomputable def dv_diamond_unique_dim (k : ℕ) : ℝ := ENNReal.toReal (dimH (dv_repeater_threshold k '' dv_diamond_unique_schedules k))

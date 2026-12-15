import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterParallel

/-!
# dv_repeater_parallel_zero

Topic: quantum_mechanics   Node: 121d81524508

Provenance: formalization of a published result. Source: arXiv:2612.01750, Section 3

For any integer k ≥ 1, the parallel concentration output at concurrence 0 is 0.
-/

/-- At zero concurrence, the parallel concentration output is zero for all positive widths. -/
lemma dv_repeater_parallel_zero (k : ℕ) (hk : 1 ≤ k) :
    dv_repeater_parallel k 0 = 0 := by
  dsimp [dv_repeater_parallel, dv_sp_large_schmidt]
  norm_num

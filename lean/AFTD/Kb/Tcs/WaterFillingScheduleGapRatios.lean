import AFTD.Prelude
import AFTD.Kb.Tcs.IdenticalParallelMachinesOpt
import AFTD.Kb.Tcs.WaterFillingLpOpt

/-!
# water_filling_schedule_gap_ratios

Topic: approximation   Node: 7443b69314e5

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731, §§3 and 6, relaxation gap of LP (2), restricted to nonempty instances to form the ratio.

The set of all ratios of the optimal total weighted completion time to the water-filling LP optimum, over every positive finite number of identical machines, every positive finite number of jobs, and all positive real processing times and weights.
-/

noncomputable def water_filling_schedule_gap_ratios : Set ℝ := {q | ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n) (p w : Fin n → ℝ), (∀ j, 0 < p j) ∧ (∀ j, 0 < w j) ∧ q = identical_parallel_machines_opt m n p w / water_filling_lp_opt m n p w}

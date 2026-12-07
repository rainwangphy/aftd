import AFTD.Prelude
import AFTD.Kb.Tcs.IdenticalParallelMachinesOpt
import AFTD.Kb.Tcs.WaterFillingLpOpt
import AFTD.Kb.Tcs.WaterFillingMixedPrefixAssignmentCriterion
import AFTD.Kb.Tcs.WaterFillingTwoPoolSimultaneousPrefixBound

/-!
# water_filling_lp_relaxation_gap_open_problem

Topic: approximation   Node: 8c969ca2b090

Provenance: formalization of a published result. Source: arXiv:2611.30731 Sec. 6, para. 3

The relaxation gap of the water-filling LP relaxation for identical parallel machine scheduling is strictly less than $(1+\sqrt{2})/2$: there exists a constant $c < (1+\sqrt{2})/2$ such that for any number of machines $m \ge 1$, any number of jobs $n$, and any positive processing times $p$ and weights $w$, the optimal schedule cost is at most $c$ times the water-filling LP optimal value.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_lp_relaxation_gap_open_problem_constant_margin : 1+2*(1/10^21:ℝ) ≤ (1+Real.sqrt 2)/2-1/10^24 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  nlinarith

/-- Open Problem OP-2336: whether the exact relaxation gap of the water-filling LP relaxation is strictly less than (1 + sqrt 2)/2. -/
theorem water_filling_lp_relaxation_gap_open_problem :
    ∃ c : ℝ, c < (1 / 2 : ℝ) * (1 + Real.sqrt 2) ∧
      ∀ (m n : ℕ) (hm : 1 ≤ m) (p w : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hw : ∀ j, 0 < w j),
        identical_parallel_machines_opt m n p w ≤ c * water_filling_lp_opt m n p w := by
  let c : ℝ := (1+Real.sqrt 2)/2-1/10^24
  refine ⟨c, by dsimp [c]; linarith, ?_⟩
  apply water_filling_mixed_prefix_assignment_criterion c (1/10^21)
    (by dsimp [c]; linarith [water_filling_lp_relaxation_gap_open_problem_constant_margin]) (by norm_num) (by norm_num)
  exact water_filling_two_pool_simultaneous_prefix_bound

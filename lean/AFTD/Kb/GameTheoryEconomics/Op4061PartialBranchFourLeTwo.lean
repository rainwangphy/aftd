import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairCurveBranch

/-!
# op_4061_partial_branch_four_le_two

Topic: fair_division   Node: b2fb82665270

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

For 1 < d ≤ 4, the k = 4 branch of the EF1 discount repair curve is bounded above by the k = 2 branch.
-/

/-- For d in (1, 4], the k = 4 branch does not exceed the k = 2 branch. -/
theorem op_4061_partial_branch_four_le_two (d : ℝ) (h1 : 1 < d) (h2 : d ≤ 4) :
    ef1_repair_curve_branch d 4 ≤ ef1_repair_curve_branch d 2 := by
  have _ := h1
  dsimp [ef1_repair_curve_branch]
  refine (min_le_right _ _).trans ?_
  linarith

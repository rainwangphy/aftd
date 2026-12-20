import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairCurveBranch

/-!
# op_4061_partial_branch_four_gt_two_at_five

Topic: fair_division   Node: acdf35581eb1

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

At discount factor d = 5, the k = 4 branch strictly exceeds the k = 2 branch (giving 9 > 7).
-/

/-- At d = 5, the k = 4 branch of the discount envelope strictly exceeds the k = 2 branch. -/
theorem op_4061_partial_branch_four_gt_two_at_five :
    ef1_repair_curve_branch 5 2 < ef1_repair_curve_branch 5 4 := by
  unfold ef1_repair_curve_branch
  norm_num

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairCurveBranch

/-!
# op_4061_partial_branch_two

Topic: fair_division   Node: 3a6bad8ee3a2

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

For every real d, the k = 2 branch of the EF1 discount curve is B_2(d) = d + 2.
-/

/-- The k = 2 branch of the EF1 discount envelope evaluates to d + 2. -/
theorem op_4061_partial_branch_two (d : ℝ) :
    ef1_repair_curve_branch d 2 = d + 2 := rfl

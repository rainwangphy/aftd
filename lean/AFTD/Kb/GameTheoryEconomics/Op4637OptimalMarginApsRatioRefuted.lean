import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OptimalMarginApsRatioEqOne
import AFTD.Kb.GameTheoryEconomics.OptimalMarginApsRatio

/-!
# op_4637_optimal_margin_aps_ratio_refuted

Topic: fair_division   Node: 1872ec45164b

Provenance: helper lemma. step towards op_4637_optimal_margin_aps_ratio

The formalized target of open problem OP-4637 is false: under the KB's `anyprice_share` / `margin_aps_guarantee` definitions, `optimal_margin_aps_ratio = 1`, which violates the claimed upper bound 3/7.
-/

/-- `¬ (1/4 < optimal_margin_aps_ratio ∧ optimal_margin_aps_ratio ≤ 3/7)` under the KB definitions. -/
theorem op_4637_optimal_margin_aps_ratio_refuted :
    ¬ (1 / 4 < optimal_margin_aps_ratio ∧ optimal_margin_aps_ratio ≤ 3 / 7) := by
  rw [optimal_margin_aps_ratio_eq_one]
  norm_num

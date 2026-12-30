import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSevenOddHalf
import AFTD.Kb.Tcs.AlternatingTverbergSevenProjected14
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_seven_dim_fourteen

Topic: combinatorics   Node: 5eec9e43bc00

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Exact integer projected lift from experiments 91728, 91742, 91746 in state/campaigns/op_4489_tolerance_additivity/lift-14.json.

In dimension fourteen for seven colors, each additional deletion raises the alternating threshold by exactly seven.
-/

/-- In dimension fourteen for seven colors, each additional deletion raises the alternating threshold by exactly seven. -/
theorem alternating_tverberg_seven_dim_fourteen (t : ℕ) :
    alternating_tverberg_number 14 7 t = alternating_tverberg_number 14 7 0 + 7*t := by
  exact alternating_tverberg_seven_odd_half 3 alternating_tverberg_seven_projected_14 t

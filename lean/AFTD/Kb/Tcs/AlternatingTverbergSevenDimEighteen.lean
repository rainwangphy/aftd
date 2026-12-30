import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSevenOddHalf
import AFTD.Kb.Tcs.AlternatingTverbergSevenCompatibleBlocks
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_seven_dim_eighteen

Topic: combinatorics   Node: b844a669d93c

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Integer projected lift from the pair of experiments 91823 and 91824, checked in 91826 and 91890. Data in state/campaigns/op_4489_tolerance_additivity/lift-18.json.

In dimension eighteen for seven colors, each additional deletion raises the alternating threshold by exactly seven.
-/

/-- In dimension eighteen for seven colors, each additional deletion raises the alternating threshold by exactly seven. -/
theorem alternating_tverberg_seven_dim_eighteen (t : ℕ) :
    alternating_tverberg_number 18 7 t = alternating_tverberg_number 18 7 0 + 7*t := by
  exact alternating_tverberg_seven_odd_half 4 (alternating_tverberg_seven_compatible_blocks 9 (by decide)) t

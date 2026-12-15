import AFTD.Prelude
import AFTD.Kb.Tcs.TripleBlockMinimum
import AFTD.Kb.Tcs.WeightedMaxCutLinearCombination

/-!
# triple_block_minimum_zero

Topic: graphs   Node: 060e5f4e38e8

Provenance: helper lemma. scout/2612-00371-beyond-the-first-two-choice-number-thresholds-of-complete-b.md

The three-block transversal weight minimum at deficit zero equals 1.
-/

/-- The candidate minimum transversal weight for triples at deficit 0 is 1. -/
theorem triple_block_minimum_zero : triple_block_minimum 0 = 1 := by first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination | (simp only [triple_block_minimum] at *; first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination)

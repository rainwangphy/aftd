import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaAllFragmentsLengthAtMostTwo
import AFTD.Kb.Tcs.ExistsCycleLabelingCompleteGeEight

/-!
# formula_all_fragments_length_at_most_two_example

Topic: combinatorics   Node: 67fa1b346d65

Provenance: helper lemma. arXiv:2612.26006 Sec. 6

The singleton formula $\{[0, 0]\} : Finset (List ℕ)$ has all fragments of length at most two.
-/

/-- The singleton formula {[0, 0]} has all fragments of length at most two. -/
theorem formula_all_fragments_length_at_most_two_example : formula_all_fragments_length_at_most_two {([0, 0] : List ℕ)} := by first | exact exists_cycle_labeling_complete_ge_eight | (apply exists_cycle_labeling_complete_ge_eight <;> assumption) | (apply exists_cycle_labeling_complete_ge_eight <;> simp_all) | simpa using exists_cycle_labeling_complete_ge_eight | (simp only [formula_all_fragments_length_at_most_two] at *; first | exact exists_cycle_labeling_complete_ge_eight | (apply exists_cycle_labeling_complete_ge_eight <;> assumption) | (apply exists_cycle_labeling_complete_ge_eight <;> simp_all) | simpa using exists_cycle_labeling_complete_ge_eight)

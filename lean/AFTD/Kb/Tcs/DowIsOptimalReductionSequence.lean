import AFTD.Prelude
import AFTD.Kb.Tcs.DowIsReductionSequence
import AFTD.Kb.Tcs.DowPatternRecurrenceIndex

/-!
# dow_is_optimal_reduction_sequence

Topic: combinatorics   Node: 907bedc577a7

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

A reduction sequence seq of a word w is optimal if its length (number of reductions, seq.length - 1) equals the pattern recurrence index PI(w).
-/

/-- A reduction sequence of w is optimal if its length is PI(w). -/
noncomputable def dow_is_optimal_reduction_sequence {α : Type*} (w : List α) (seq : List (List α)) : Prop := dow_is_reduction_sequence w seq ∧ seq.length - 1 = dow_pattern_recurrence_index w

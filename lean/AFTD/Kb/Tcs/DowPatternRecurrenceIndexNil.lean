import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternRecurrenceIndex
import AFTD.Kb.Tcs.DowReduction
import AFTD.Kb.Tcs.DowIsReductionSequence

/-!
# dow_pattern_recurrence_index_nil

Topic: combinatorics   Node: cd5e510fe72e

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.1

The pattern recurrence index of the empty word is zero.
-/

/-- The pattern recurrence index of the empty word is 0. -/
theorem dow_pattern_recurrence_index_nil {α : Type*} : dow_pattern_recurrence_index ([] : List α) = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  refine ⟨[[]], ?_, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  exact List.isChain_singleton []

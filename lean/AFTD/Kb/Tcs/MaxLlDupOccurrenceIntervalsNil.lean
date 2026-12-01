import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupOccurrenceIntervals
import AFTD.Kb.Tcs.NotIsStringAttractorEmpty

/-!
# max_ll_dup_occurrence_intervals_nil

Topic: combinatorics   Node: 03c948dd302d

Provenance: helper lemma. folklore

For any type α with decidable equality, the family of consecutive occurrence intervals of the empty list ([] : List α) is the empty finite set ∅.
-/

/-- The empty string has no consecutive occurrence intervals. -/
theorem max_ll_dup_occurrence_intervals_nil {α : Type*} [DecidableEq α] :
    max_ll_dup_occurrence_intervals ([] : List α) = ∅ := by first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty | (simp only [max_ll_dup_occurrence_intervals] at *; first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty)

import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupOccurrences
import AFTD.Kb.Tcs.NotIsStringAttractorEmpty

/-!
# max_ll_dup_occurrences_nil

Topic: combinatorics   Node: a08adb61062f

Provenance: helper lemma. arXiv:2611.35916, Section 2.2

For any type α with decidable equality and any symbol a of type α, the occurrence list max_ll_dup_occurrences ([] : List α) a is empty.
-/

/-- The occurrence list of any symbol in the empty list is empty. -/
theorem max_ll_dup_occurrences_nil {α : Type*} [DecidableEq α] (a : α) :
    max_ll_dup_occurrences ([] : List α) a = [] := by first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty | (simp only [max_ll_dup_occurrences] at *; first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty)

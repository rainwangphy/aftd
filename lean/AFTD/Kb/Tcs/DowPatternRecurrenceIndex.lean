import AFTD.Prelude
import AFTD.Kb.Tcs.DowIsReductionSequence

/-!
# dow_pattern_recurrence_index

Topic: combinatorics   Node: 7a2bbea3fe82

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.1

The pattern recurrence index PI(w) of a word w is the minimum number of reductions (length minus one) in a reduction sequence from w to the empty word.
-/

/-- The pattern recurrence index PI(w) is the minimum length of a reduction sequence from w to []. -/
noncomputable def dow_pattern_recurrence_index {α : Type*} (w : List α) : ℕ := sInf { t : ℕ | ∃ seq : List (List α), dow_is_reduction_sequence w seq ∧ seq.length - 1 = t }

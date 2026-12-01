import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupIsLetterDuplicated

/-!
# max_ll_dup_opt

Topic: algorithms   Node: c83a49e5db51

Provenance: formalization of a published result. Source: arXiv:2611.35916 Problem 2.2

The optimum value of Max-LL-DUP on a string S is the supremum of the alphabet size (number of distinct symbols) of any letter-duplicated subsequence T of S.
-/

/-- The maximum number of distinct symbols in a letter-duplicated subsequence of S. -/
noncomputable def max_ll_dup_opt {α : Type*} [DecidableEq α] (S : List α) : ℕ := sSup { n : ℕ | ∃ T, T.Sublist S ∧ MaxLlDupIsLetterDuplicated T ∧ n = T.toFinset.card }

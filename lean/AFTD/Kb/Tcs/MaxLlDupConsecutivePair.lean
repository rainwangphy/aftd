import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupOccurrences

/-!
# max_ll_dup_consecutive_pair

Topic: combinatorics   Node: 685a44025d4e

Provenance: formalization of a published result. Source: arXiv:2611.35916, Section 2.2

For any type α with decidable equality, any list S of elements of α, any symbol a of type α, and natural numbers l and r, max_ll_dup_consecutive_pair S a l r holds if there exists a natural number i such that the i-th element of max_ll_dup_occurrences S a is l and the (i+1)-th element is r.
-/

/-- Predicate asserting that l and r are two consecutive occurrence indices of symbol a in S. -/
def max_ll_dup_consecutive_pair {α : Type*} [DecidableEq α] (S : List α) (a : α) (l r : ℕ) : Prop := ∃ i : ℕ, (max_ll_dup_occurrences S a)[i]? = some l ∧ (max_ll_dup_occurrences S a)[i + 1]? = some r

import AFTD.Prelude

/-!
# max_ll_dup_occurrences

Topic: combinatorics   Node: 12fffe377629

Provenance: formalization of a published result. Source: arXiv:2611.35916, Section 2.2

For any type α with decidable equality, any list S of elements of α, and any symbol a of type α, max_ll_dup_occurrences S a is the list of indices i in range (S.length) such that S[i]? = some a.
-/

/-- Sorted list of occurrence indices of symbol a in list S. -/
def max_ll_dup_occurrences {α : Type*} [DecidableEq α] (S : List α) (a : α) : List ℕ := (List.range S.length).filter fun i => S[i]? = some a

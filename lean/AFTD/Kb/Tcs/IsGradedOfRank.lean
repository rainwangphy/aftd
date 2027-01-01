import AFTD.Prelude

/-!
# is_graded_of_rank

Topic: combinatorics   Node: a03cf71c34af

Provenance: formalization of a published result. Source: arXiv:2612.45590 Section 1; Stanley EC1 Section 3.1

A partially ordered set is graded of rank r if every maximal chain has length r, that is, contains r + 1 elements.
-/

/-- A partially ordered set is graded of rank r if all its maximal chains (flags) have cardinality r + 1. -/
def is_graded_of_rank (α : Type*) [PartialOrder α] (r : ℕ) : Prop :=
  ∀ C : Flag α, Nat.card C = r + 1

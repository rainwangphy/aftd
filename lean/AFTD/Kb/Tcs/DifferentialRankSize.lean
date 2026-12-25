import AFTD.Prelude

/-!
# differentialRankSize

Topic: combinatorics   Node: d79d9f71d291

Provenance: formalization of a published result. Source: arXiv:2612.38670, Section 1; Stanley 1988, Section 1

The n-th rank size of a graded poset is the cardinality of the set of elements of grade n.
-/

/-- The size of the n-th rank of a graded poset. -/
noncomputable def differentialRankSize (α : Type*) [Preorder α] [GradeOrder ℕ α] (n : ℕ) : ℕ := Nat.card {x : α // grade ℕ x = n}

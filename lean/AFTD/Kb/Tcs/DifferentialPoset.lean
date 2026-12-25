import AFTD.Prelude

/-!
# DifferentialPoset

Topic: combinatorics   Node: 8e2376c6403f

Provenance: formalization of a published result. Source: arXiv:2612.38670, Section 1; Stanley 1988, Definition 1.1

An r-differential poset is a graded poset with a unique minimal element such that every element covering k elements is covered by k + r elements, and any two distinct elements have the same number of common upper covers as common lower covers.
-/

/-- An r-differential poset is a graded poset with bottom element satisfying the Stanley covering relations. -/
class DifferentialPoset (r : ℕ) (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] : Prop where
  card_covby (x : α) :
    Nat.card {z : α // x ⋖ z} = Nat.card {w : α // w ⋖ x} + r
  card_common_covby (x y : α) (h : x ≠ y) :
    Nat.card {z : α // x ⋖ z ∧ y ⋖ z} = Nat.card {w : α // w ⋖ x ∧ w ⋖ y}

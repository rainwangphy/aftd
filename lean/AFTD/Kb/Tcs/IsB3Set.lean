import AFTD.Prelude

/-!
# is_b3_set

Topic: combinatorics   Node: 2f54c67a39f8

Provenance: formalization of a published result. Source: arXiv:2612.20231

A subset A of an additive commutative monoid G is a B_3 set if all sums of 3 elements of A (repetitions allowed) uniquely determine the multiset of summands.
-/

/-- Predicate that a subset of an additive commutative monoid is a B_3 set: all sums of 3 elements uniquely determine the multiset of summands. -/
def is_b3_set {G : Type*} [AddCommMonoid G] (A : Set G) : Prop := ∀ (s t : Multiset G), (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
    s.card = 3 → t.card = 3 → s.sum = t.sum → s = t

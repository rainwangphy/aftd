import AFTD.Prelude

/-!
# tiles_integers

Topic: elementary_number_theory   Node: c4fd91f88cea

Provenance: formalization of a published result. Source: arXiv:2612.28014 Section 1

A finite subset A of the integers ℤ tiles ℤ by translation if there exists a subset B of ℤ such that every integer x can be uniquely written as a + b with a ∈ A and b ∈ B.
-/

/-- A finite subset A of ℤ tiles ℤ by translation if there is a complement B such that every integer is uniquely representable as a + b with a ∈ A and b ∈ B. -/
def tiles_integers (A : Finset ℤ) : Prop := ∃ B : Set ℤ, ∀ x : ℤ, ∃! a, a ∈ A ∧ x - a ∈ B

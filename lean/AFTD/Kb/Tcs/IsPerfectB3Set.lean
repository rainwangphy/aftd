import AFTD.Prelude

/-!
# is_perfect_b3_set

Topic: combinatorics   Node: 0122dc587019

Provenance: formalization of a published result. Source: arXiv:2612.20231 Definition 1.1

A subset A of a finite additive abelian group G is a perfect B_3 set if all sums of three elements of A, repetitions allowed, are distinct (that is, any two multisets of size 3 with elements in A having equal sum are identical) and 2A - A = G (as finsets, (A + A) - A = Finset.univ).
-/

open Pointwise in
/-- A subset A of a finite additive abelian group G is a perfect B_3 set if all sums of 3 elements of A are distinct for distinct multisets and 2A - A = G. -/
def is_perfect_b3_set {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) : Prop :=
  (∀ m₁ m₂ : Multiset G, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) ∧
  A + A - A = Finset.univ

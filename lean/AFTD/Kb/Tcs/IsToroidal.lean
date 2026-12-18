import AFTD.Prelude

/-!
# is_toroidal

Topic: quantum   Node: 298f3611eef9

Provenance: formalization of a published result. Source: arXiv:2003.14405, Section 5, Eq. 90

A matrix C of order n is toroidal if it can be expressed as a convex combination of rank-one matrices u u† with positive weights summing to one, where every entry of each vector u has modulus one.
-/

open scoped BigOperators in
/-- A matrix is toroidal if it is a convex combination of rank-one correlation matrices with entries of unit modulus. -/
def is_toroidal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
    (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
    (∀ j k, ‖u j k‖ = 1) ∧
    C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))

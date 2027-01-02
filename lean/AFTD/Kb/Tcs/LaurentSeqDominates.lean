import AFTD.Prelude

/-!
# laurent_seq_dominates

Topic: combinatorics   Node: 3181612e4136

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 3, equation (5)

Given two Laurent polynomials A and B with real coefficients, laurent_seq_dominates A B asserts that for all integers p and q such that p < q, the product A.coeff q * B.coeff p is less than or equal to A.coeff p * B.coeff q.
-/

/-- Sequence dominance A ⪯ B for Laurent polynomials. -/
def laurent_seq_dominates (A B : LaurentPolynomial ℝ) : Prop := ∀ p q : ℤ, p < q → A.coeff q * B.coeff p ≤ A.coeff p * B.coeff q

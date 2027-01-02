import AFTD.Prelude

/-!
# laurent_is_nonneg

Topic: combinatorics   Node: e5a70ab44dde

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 3

A Laurent polynomial A with real coefficients is nonnegative if every coefficient A.coeff s is nonnegative.
-/

/-- A Laurent polynomial has nonnegative coefficients. -/
def laurent_is_nonneg (A : LaurentPolynomial ℝ) : Prop := ∀ s : ℤ, 0 ≤ A.coeff s

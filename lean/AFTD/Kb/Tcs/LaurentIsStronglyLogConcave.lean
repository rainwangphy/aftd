import AFTD.Prelude

/-!
# laurent_is_strongly_log_concave

Topic: combinatorics   Node: 43e2472916ab

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 3

A Laurent polynomial $D$ with real coefficients is strongly log-concave if for all integers $p \le q$, $D.\operatorname{coeff}(p - 1) \cdot D.\operatorname{coeff}(q + 1) \le D.\operatorname{coeff}(p) \cdot D.\operatorname{coeff}(q)$.
-/

/-- Strong log-concavity for Laurent polynomials. -/
def laurent_is_strongly_log_concave (D : LaurentPolynomial ℝ) : Prop := ∀ p q : ℤ, p ≤ q → D.coeff (p - 1) * D.coeff (q + 1) ≤ D.coeff p * D.coeff q

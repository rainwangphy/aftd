import AFTD.Prelude

/-!
# poly_is_log_concave

Topic: combinatorics   Node: 71786d29c752

Provenance: formalization of a published result. Source: arXiv:2612.26438, Section 1

A polynomial p with real coefficients is log-concave if its coefficient sequence (a_k) satisfies a_k^2 ≥ a_{k-1} * a_{k+1} for all k ≥ 1.
-/

/-- A real polynomial is log-concave if its coefficient sequence satisfies a_k^2 ≥ a_{k-1} a_{k+1} for all k ≥ 1. -/
def poly_is_log_concave (p : Polynomial ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → (p.coeff (k - 1)) * (p.coeff (k + 1)) ≤ (p.coeff k) ^ 2

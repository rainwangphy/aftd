import AFTD.Prelude

/-!
# real_polynomial_is_unimodal

Topic: combinatorics   Node: 78c5258a2ee6

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 1

A polynomial with real coefficients is unimodal if its sequence of coefficients is weakly increasing up to some index m and weakly decreasing thereafter.
-/

/-- A real polynomial is unimodal if its coefficients are weakly increasing up to some index and weakly decreasing thereafter. -/
def real_polynomial_is_unimodal (p : Polynomial ℝ) : Prop := ∃ m : ℕ, (∀ ⦃i j⦄, i ≤ j → j ≤ m → p.coeff i ≤ p.coeff j) ∧
           (∀ ⦃i j⦄, m ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)

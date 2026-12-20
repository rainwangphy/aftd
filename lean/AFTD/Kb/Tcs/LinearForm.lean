import AFTD.Prelude

/-!
# linear_form

Topic: combinatorics   Node: 1377205b96b0

Provenance: formalization of a published result. Source: arXiv:2612.27459 Section 2.1

For a vector e in ℂ^d, the linear form ℓ_e is the polynomial ∑_{i=1}^d e_i z_i.
-/

/-- The linear form polynomial ℓ_e(z) = ∑ e_i z_i associated to a vector e in ℂ^d. -/
noncomputable def linear_form {d : ℕ} (e : EuclideanSpace ℂ (Fin d)) : MvPolynomial (Fin d) ℂ := ∑ i : Fin d, MvPolynomial.C (e i) * MvPolynomial.X i

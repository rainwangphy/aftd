import AFTD.Prelude

/-!
# fischer_inner

Topic: combinatorics   Node: 2b8eeff2fc33

Provenance: formalization of a published result. Source: arXiv:2612.27459 Section 2.1

The Fischer inner product of two polynomials f and g in d complex variables is the sum over multi-indices α of α! f_α conj(g_α).
-/

/-- The Fischer inner product on multivariate complex polynomials in d variables. -/
noncomputable def fischer_inner {d : ℕ} (f g : MvPolynomial (Fin d) ℂ) : ℂ := ∑ α ∈ f.support, ((∏ i ∈ α.support, Nat.factorial (α i) : ℂ) * MvPolynomial.coeff α f * star (MvPolynomial.coeff α g))

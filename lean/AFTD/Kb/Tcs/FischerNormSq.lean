import AFTD.Prelude

/-!
# fischer_norm_sq

Topic: combinatorics   Node: e35c7ccb734e

Provenance: formalization of a published result. Source: arXiv:2612.27459 Section 2.1

The squared Fischer norm of a polynomial f is the sum over multi-indices α of α! |f_α|².
-/

/-- The squared Fischer norm of a multivariate complex polynomial. -/
noncomputable def fischer_norm_sq {d : ℕ} (f : MvPolynomial (Fin d) ℂ) : ℝ := ∑ α ∈ f.support, (∏ i ∈ α.support, (Nat.factorial (α i) : ℝ)) * Complex.normSq (MvPolynomial.coeff α f)

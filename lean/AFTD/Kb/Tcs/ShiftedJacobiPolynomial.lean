import AFTD.Prelude

/-!
# shifted_jacobi_polynomial

Topic: combinatorics   Node: 36bc092ee928

Provenance: formalization of a published result. Source: Standard explicit formula for Jacobi polynomials P_n^(α,β)(z) as a sum over s of C(n+α,n-s) C(n+β,s) ((z-1)/2)^s ((z+1)/2)^(n-s), at z = 2X-1.

For m : ℕ and α β : ℝ (in this order), shifted_jacobi_polynomial m α β is the real polynomial (Polynomial ℝ) equal to the sum over s in Finset.range (m+1) of C (Ring.choose (m+α) (m-s) * Ring.choose (m+β) s) * (X-1)^s * X^(m-s), where Ring.choose is the generalized binomial coefficient of a real upper argument and m-s is natural subtraction. This is the standard Jacobi polynomial P_m^(α,β)(2X-1).
-/

noncomputable def shifted_jacobi_polynomial (m : ℕ) (α β : ℝ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (m+1),
    Polynomial.C (Ring.choose ((m:ℝ)+α) (m-s) * Ring.choose ((m:ℝ)+β) s) * (Polynomial.X-1)^s * Polynomial.X^(m-s)

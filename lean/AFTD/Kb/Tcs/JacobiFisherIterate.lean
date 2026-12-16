import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# jacobi_fisher_iterate

Topic: combinatorics   Node: 72231724d133

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); its iterates F_k, verbatim.

For a b : ℝ and p : ℕ, jacobi_fisher_iterate a b p : ℕ → Polynomial ℝ is defined by recursion on k. At 0 it is X^(p % 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p % 2)))^2, with p/2 and p % 2 the natural-number quotient and remainder, the remainder cast to ℝ. At k+1, writing F for the value at k, it is X*(1-X)*F'' + (C a - C (a+b) * X)*F' + C ((p-k)*(p-k+a+b-1)) * F, where F' and F'' are the formal derivative and second derivative (Polynomial.derivative) and p-k is the real number (p:ℝ)-(k:ℝ).
-/

noncomputable def jacobi_fisher_iterate (a b : ℝ) (p : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X^(p%2) * (shifted_jacobi_polynomial (p/2) b (a-1+((p%2 : ℕ):ℝ)))^2
  | k+1 =>
      Polynomial.X*(1-Polynomial.X)*Polynomial.derivative (Polynomial.derivative (jacobi_fisher_iterate a b p k))
      + (Polynomial.C a - Polynomial.C (a+b) * Polynomial.X)*Polynomial.derivative (jacobi_fisher_iterate a b p k)
      + Polynomial.C (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)) * jacobi_fisher_iterate a b p k

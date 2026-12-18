import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherAngularTransfer
import AFTD.Kb.Tcs.JacobiFisherTerminalIteratesNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherUltrasphericalStrict
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# jacobi_fisher_half_line_nonneg

Topic: combinatorics   Node: 9ac11f001cb0

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. A possible full-order case along a=1/2. The planar Fourier test at b=1/2 is in op3583_trig_test. The general b case is suggested by a shifted ultraspherical addition formula (DLMF 18.18.8).

For a=1/2 and every real b≥1/2, at every natural order p≥2 and every integer index 0≤k≤p the iterate is nonnegative at every x in [0,1]. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

theorem jacobi_fisher_half_line_nonneg :
  ∀ (b : ℝ), 1/2 ≤ b → ∀ (p : ℕ), 2 ≤ p → ∀ (k : ℕ), k ≤ p →
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate (1/2) b p k).eval x := by
  intro b hb p hp k hk x hx
  by_cases h : k = 0
  · rw [h, jacobi_fisher_iterate, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_pow]
    exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)
  by_cases ht : p - 1 ≤ k
  · exact jacobi_fisher_terminal_iterates_nonneg _ _ (by norm_num) (by linarith) p hp k ht hk x hx
  exact (jacobi_fisher_ultraspherical_strict b hb p k (by omega) (by omega) x hx).le

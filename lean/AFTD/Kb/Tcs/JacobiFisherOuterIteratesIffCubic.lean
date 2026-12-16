import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherCubicNonneg
import AFTD.Kb.Tcs.JacobiFisherAllQuadraticsIffCubic
import AFTD.Kb.Tcs.JacobiFisherTerminalIteratesNonneg
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# jacobi_fisher_outer_iterates_iff_cubic

Topic: combinatorics   Node: 32bf787c4acf

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Use the known first-iterate criterion, the classification for the last three iterates, and the third-moment cubic formula and square certificate. This covers all k at orders through five.

For 0<a≤b the inequality 2a²+2ab+4a−b−1≥0 is necessary and sufficient for nonnegativity on [0,1] for all orders p≥2 at each index 0≤k≤p with k≤1 or k≥p−3. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

theorem jacobi_fisher_outer_iterates_iff_cubic (a b : ℝ) (ha : 0<a) (hab : a ≤ b) :
    (∀ p : ℕ, 2 ≤ p → ∀ k ≤ p, k ≤ 1 ∨ p ≤ k+3 → ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p k).eval x) ↔ 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
  have hb := ha.trans_le hab
  constructor
  · intro h
    apply (jacobi_fisher_first_iterate_iff_cubic a b ha hab).mp
    exact fun p hp => h p hp 1 (by omega) (by omega)
  intro hc p hp k hk ks x hx
  rcases (show k=0 ∨ k=1 ∨ (p-1 ≤ k) ∨ k=p-2 ∨ (4≤p ∧ k=p-3) by omega) with u|u|u|u|u
  · subst k
    rw [jacobi_fisher_iterate,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X]
    exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _)
  · subst k
    exact (jacobi_fisher_first_iterate_iff_cubic a b ha hab).mpr hc p hp x hx
  · exact jacobi_fisher_terminal_iterates_nonneg a b ha hb p hp k u hk x hx
  · rw [u]
    exact (jacobi_fisher_all_quadratics_iff_cubic a b ha hb).mpr hc p hp x hx
  rw [u.2]
  exact jacobi_fisher_cubic_nonneg a b ha hab hc p u.1 x hx

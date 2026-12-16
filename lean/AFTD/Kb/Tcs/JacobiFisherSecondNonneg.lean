import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherSecondHalfNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherOuterIteratesIffCubic
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherSecondSubhalfEven
import AFTD.Kb.Tcs.JacobiFisherSecondSubhalfOdd

/-!
# jacobi_fisher_second_nonneg

Topic: combinatorics   Node: 2a07307c8ce5

Provenance: original. Related work: OP-3727, a two-parameter positivity problem proposed here for the angular tests motivated by arXiv:2612.17520, Section 4. Extending the second-iterate calculation below a=1/2, combine a shifted Jacobi equation near one, a determinant estimate in the angular ratio x/(1−x) and an alternating-series bound near zero. Use (1−2a)m(m+a+b+e) ≤ m((1−2a)(m+e)+5a−1) to absorb the adverse low coefficients of the determinant.

For all real a,b with 0 < a ≤ b and 2a²+2ab+4a−b−1 ≥ 0, every natural order p ≥ 2 and every x in [0,1], the second Jacobi–Fisher iterate F₂(x) is nonnegative. Write p=2m+e, e=0 or 1. The initial polynomial is x^e times the square of the shifted Jacobi polynomial with parameters b,a−1+e and degree m. With q=p−k the next iterate is x(1−x)Fₖ″+[a−(a+b)x]Fₖ′+q(q+a+b−1)Fₖ.
-/

open Polynomial JacobiFirstIterate

open JFSecond in
theorem jacobi_fisher_second_nonneg (a b : ℝ) (ha : 0<a) (hab : a ≤ b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1)
    (p : ℕ) (hp : 2 ≤ p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (jacobi_fisher_iterate a b p 2).eval x := by
  rcases le_or_gt (1/2) a with l|l
  · exact jacobi_fisher_second_half_nonneg _ _ l hab p hp x hx
  have low : 1/4 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤1-2*a by linarith) (sub_nonneg.mpr hab)]
  by_cases hs : p≤5
  · exact (jacobi_fisher_outer_iterates_iff_cubic a b ha hab).mpr hc p hp 2 hp (by omega) x hx
  have he := jacobi_fisher_endpoints_nonneg a b ha (ha.trans_le hab) p hp 2 hp
  rcases hx.1.eq_or_lt with u|h
  · rw [←u]; exact he.1
  rcases hx.2.eq_or_lt with u|r
  · rw [u]; exact he.2
  apply nonneg_of_mul_nonneg_right _ (show 0<1-x by linarith)
  rw [step]
  obtain ⟨m,hm,ep⟩ : ∃ m : ℕ, 3 ≤ m ∧ (p=2*m ∨ p=2*m+1) := ⟨p/2,by omega,by omega⟩
  rcases ep with ep|ep
  · rw [ep,first_even]
    push_cast
    have hh := start m a b 0
    rw [show 2*(m:ℝ)-1=2*m+0-1 by ring,jet _ _ _ _ _ _ hh.eq, even_value]
    exact mul_nonneg (by norm_num) (jacobi_fisher_second_subhalf_even _ _ _ m hm low l hab hc h r _ hh)
  rw [ep,first_odd]
  push_cast
  have hh := start m a b 1
  rw [jet _ _ _ _ _ _ hh.eq, odd_value]
  exact mul_nonneg (by norm_num) (jacobi_fisher_second_subhalf_odd _ _ _ m hm low l hab hc h r _ hh)

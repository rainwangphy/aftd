import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherSevenMiddleStrict
import AFTD.Kb.Tcs.JacobiFisherOrderThreeIff
import AFTD.Kb.Tcs.JacobiFisherOuterIteratesIffCubic
import AFTD.Kb.Tcs.JacobiFisherSecondNonneg

/-!
# jacobi_fisher_orders_le_seven_iff_cubic

Topic: combinatorics   Node: 9317ab3e8a50

Provenance: helper lemma. OP-3727. A two-parameter iterate problem motivated by arXiv:2612.17520, Section 4. Use order three for necessity. For sufficiency, combine the two outer ranges and the second iterate bound, leaving just the strictly positive quartic at order seven.

For real 0<a≤b, the cubic condition 2a²+2ab+4a−b−1≥0 characterizes nonnegativity of every Jacobi–Fisher iterate on [0,1] simultaneously for all orders from two through seven. At p=2m+e with e=0 or 1 the initial polynomial is x^e times the square of the degree m shifted Jacobi polynomial of parameters b,a−1+e. With q=p−k the step is x(1−x)F″+[a−(a+b)x]F′+q(q+a+b−1)F.
-/

theorem jacobi_fisher_orders_le_seven_iff_cubic (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∀ p : ℕ, 2 ≤ p → p ≤ 7 → ∀ k ≤ p, ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p k).eval x) ↔ 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
  constructor
  · intro h
    exact (jacobi_fisher_order_three_iff a b ha (ha.trans_le hab)).mp (h 3 (by decide) (by decide))
  intro hc p hp l k hk x hx
  by_cases e : k ≤ 1 ∨ p ≤ k+3
  · exact (jacobi_fisher_outer_iterates_iff_cubic a b ha hab).mpr hc p hp k hk e x hx
  rcases (show k=2 ∨ (p=7 ∧ k=3) by omega) with rfl|⟨rfl,rfl⟩
  · exact jacobi_fisher_second_nonneg a b ha hab hc p hp x hx
  exact (jacobi_fisher_seven_middle_strict a b ha hab hc x).le

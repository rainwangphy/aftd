import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherOrderThreeIff
import AFTD.Kb.Tcs.JacobiFisherOrderTwoNonneg
import AFTD.Kb.Tcs.JacobiFisherOrderFourNonneg

/-!
# jacobi_fisher_orders_le_four_iff_cubic

Topic: combinatorics   Node: 34c959eac190

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); the conjecture restricted to orders p ≤ 4.

Let a, b be reals with 0 < a ≤ b. The polynomials jacobi_fisher_iterate a b p k, for all natural p with 2 ≤ p ≤ 4 and all k ≤ p, are nonnegative at every x in [0,1] if and only if 2a²+2ab+4a-b-1 ≥ 0. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

theorem jacobi_fisher_orders_le_four_iff_cubic (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∀ p : ℕ, 2 ≤ p → p ≤ 4 → ∀ k ≤ p, ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p k).eval x) ↔ 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
  have hb : 0 < b := ha.trans_le hab
  refine ⟨fun h => (jacobi_fisher_order_three_iff a b ha hb).1 (h 3 (by norm_num) (by norm_num)), fun hc p h2 h4 => ?_⟩
  interval_cases p
  · exact jacobi_fisher_order_two_nonneg a b ha hb
  · exact (jacobi_fisher_order_three_iff a b ha hb).2 hc
  · exact jacobi_fisher_order_four_nonneg a b ha hab hc

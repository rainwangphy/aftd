import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherOrderThreeIff

/-!
# jacobi_fisher_all_orders_implies_cubic

Topic: combinatorics   Node: 17dfff1603e2

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); its 'only if' direction.

Let a, b be positive reals. If for every natural p ≥ 2, every k ≤ p and every x in [0,1] the value at x of jacobi_fisher_iterate a b p k is nonnegative, then 2a²+2ab+4a-b-1 ≥ 0. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

theorem jacobi_fisher_all_orders_implies_cubic (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : ℕ, 2 ≤ p → ∀ k ≤ p, ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p k).eval x) : 0 ≤ 2*a^2+2*a*b+4*a-b-1 := (jacobi_fisher_order_three_iff a b ha hb).1 (h 3 (by norm_num))

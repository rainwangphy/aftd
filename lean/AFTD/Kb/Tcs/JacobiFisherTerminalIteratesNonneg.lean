import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# jacobi_fisher_terminal_iterates_nonneg

Topic: combinatorics   Node: 9048e7bac510

Provenance: helper lemma. step towards jacobi_fisher_all_orders_iff_cubic

Let a, b be positive reals. For every natural p ≥ 2 and every k with p - 1 ≤ k ≤ p, the iterate jacobi_fisher_iterate a b p k evaluated at x ∈ [0,1] is nonnegative.
-/

/-- The terminal iterates jacobi_fisher_iterate a b p k (k = p-1 and k = p) are linear and constant with positive leading coefficients, hence nonnegative on [0,1]. -/
theorem jacobi_fisher_terminal_iterates_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : p - 1 ≤ k) (hkp : k ≤ p)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval x := by
  obtain ⟨r,pr,h,l⟩ := (jacobi_fisher_last_three_formulas a b ha hb p hp).2
  rcases (show k=p-1 ∨ k=p by omega) with e|e
  · rw [e,h,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    exact mul_nonneg pr.le hx.1
  rw [e,l,Polynomial.eval_C]
  positivity

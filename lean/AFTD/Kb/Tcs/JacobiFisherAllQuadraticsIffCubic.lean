import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherQuadraticIff

/-!
# jacobi_fisher_all_quadratics_iff_cubic

Topic: combinatorics   Node: 40dc39d9850c

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Use the order-three necessity and factor the slack in the exact quadratic criterion separately for the two parities of the order.

For all a,b>0, all the quadratic iterates k=p−2 at orders p≥2 are nonnegative throughout [0,1] if and only if 2a²+2ab+4a−b−1≥0. No ordering of a,b is required. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

theorem jacobi_fisher_all_quadratics_iff_cubic (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∀ p : ℕ, 2 ≤ p → ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p (p-2)).eval x) ↔ 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
  constructor
  · intro pos
    have h := (jacobi_fisher_quadratic_iff a b ha hb 3 (by decide)).mp (pos 3 (by decide))
    norm_num at h
    linarith
  intro cond p hp
  apply (jacobi_fisher_quadratic_iff a b ha hb p hp).mpr
  let m := (↑(p/2:ℕ):ℝ)
  have pm : (1:ℝ) ≤ m := by unfold m;exact_mod_cast (by omega : 1 ≤ p/2)
  have mp : 0 < m := by linarith
  have v : 0≤ m-1 := by linarith
  rcases (show p%2=0 ∨ p%2=1 by omega) with r|r
  · have eq : (p:ℝ)=2*m := by unfold m;exact_mod_cast (by omega : p=2*(p/2))
    rw [r,Nat.cast_zero,eq]
    change 2*m*(m+a+0-1)*(a+b+1) ≤ _
    rcases eq_or_lt_of_le pm with q|q
    · rw [←q];ring_nf <;> exact le_rfl
    have l : 2 ≤ m := by
      have t : 1 < p/2 := by unfold m at q;exact_mod_cast q
      unfold m
      exact_mod_cast (by omega : 2 ≤ p/2)
    linarith only [mul_nonneg (mul_nonneg (by positivity : 0≤2*m) v)
      (add_nonneg cond (mul_nonneg ha.le (by linarith : 0≤4*m-5)))]
  have eq : (p:ℝ)=2*m+1 := by unfold m;exact_mod_cast (by omega : p=2*(p/2)+1)
  rw [r,Nat.cast_one,eq]
  change 2*m*(m+a+1-1)*(a+b+1) ≤ _
  linarith only [mul_nonneg (by positivity : 0≤2*m)
    (add_nonneg (mul_nonneg mp.le cond) (mul_nonneg (mul_nonneg ha.le v) (by positivity : 0≤4*m+1)))]

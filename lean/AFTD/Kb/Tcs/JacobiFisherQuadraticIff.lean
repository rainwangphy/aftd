import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# jacobi_fisher_quadratic_iff

Topic: combinatorics   Node: 5066b68c9d4b

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Multiply the quadratic by a and split it into T(a+1)((a+b+1)x−a)² plus (b+1)(a−T(a+b+1))x². The root of the first term is in the interval and detects the sign.

For all a,b>0 and p=2m+e≥2 the iterate at k=p−2 is nonnegative throughout [0,1] if and only if 2m(m+a+e−1)(a+b+1)≤a(p+a+b−1)p(p−1). At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

theorem jacobi_fisher_quadratic_iff (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 2 ≤ p) :
    let m := ((p/2:ℕ):ℝ)
    let e := ((p%2:ℕ):ℝ)
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b p (p-2)).eval x) ↔
    2*m*(m+a+e-1)*(a+b+1) ≤ a*((p:ℝ)+a+b-1)*p*(p-1) := by
  intro m e
  obtain ⟨c,pc,h⟩ := (jacobi_fisher_last_three_formulas a b ha hb p hp).1
  let d := ((p:ℝ)+a+b-1)*p*(p-1)
  let t := 2*m*(m+a+e-1)/d
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pd : 0 < d := by unfold d;exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have pm : (1:ℝ) ≤ m := by unfold m;exact_mod_cast (by omega : 1 ≤ p/2)
  have pe : 0 ≤ e := by unfold e;positivity
  have pt : 0 < t := div_pos (mul_pos (by positivity) (by linarith)) pd
  have id (x : ℝ) :
      a*(jacobi_fisher_iterate a b p (p-2)).eval x =
      c*(t*(a+1)*((a+b+1)*x-a)^2+(b+1)*(a-t*(a+b+1))*x^2) := by
    rw [h]
    change a*(c*((b+1)*x^2+t*((a+b+1)*(a+b+2)*x^2-2*(a+1)*(a+b+1)*x+a*(a+1)))) = _
    ring
  have eq : 0 ≤ a-t*(a+b+1) ↔ 2*m*(m+a+e-1)*(a+b+1) ≤ a*((p:ℝ)+a+b-1)*p*(p-1) := by
    unfold t
    rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ pd]
    unfold d
    simp only [mul_assoc]
    <;> ring_nf
  rw [←eq]
  constructor
  · intro pos
    let x := a/(a+b+1)
    have px : 0<x := by unfold x;positivity
    have sx : x≤1 := (div_le_one (by positivity : 0<a+b+1)).mpr (by linarith)
    have h0 := mul_nonneg ha.le (pos x ⟨px.le,sx⟩)
    rw [id,show (a+b+1)*x=a by unfold x;field_simp,sub_self,zero_pow (by decide : 2≠0),
        mul_zero,zero_add] at h0
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_right h0 pc) (pow_pos px 2)) (by positivity : 0<b+1)
  intro cond x _
  apply nonneg_of_mul_nonneg_right _ ha
  rw [id]
  exact mul_nonneg pc.le (add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) cond) (sq_nonneg _)))

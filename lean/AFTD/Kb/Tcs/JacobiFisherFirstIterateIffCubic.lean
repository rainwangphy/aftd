import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherOrderThreeIff
import AFTD.Kb.Tcs.JacobiFisherOrderTwoNonneg
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_first_iterate_iff_cubic

Topic: combinatorics   Node: 8c1c4848f22b

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); the conjecture's first step k = 1, at every order p.

Let a, b be reals with 0 < a ≤ b. The first iterates jacobi_fisher_iterate a b p 1, for all natural p ≥ 2, are nonnegative at every x in [0,1] if and only if 2a²+2ab+4a-b-1 ≥ 0. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

namespace JacobiFirstIterate
open Polynomial Finset

theorem alt_sum (N : ℕ) : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → (∀ j, f (j+1) ≤ f j) →
    0 ≤ ∑ j ∈ range N, (-1:ℝ)^j * f j ∧ ∑ j ∈ range N, (-1:ℝ)^j * f j ≤ f 0 := by
  induction N with
  | zero => intro f h0 _; simpa using h0 0
  | succ N ih =>
    intro f h0 h1
    obtain ⟨i1, i2⟩ := ih (fun j => f (j+1)) (fun j => h0 _) (fun j => h1 _)
    have he : ∑ j ∈ range (N+1), (-1:ℝ)^j * f j = f 0 - ∑ j ∈ range N, (-1:ℝ)^j * f (j+1) := by
      rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
      · simp
    rw [he]
    have := h1 0
    constructor <;> linarith

noncomputable def edge (m : ℕ) (α σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => ((m:ℝ)-j)*(m+σ+j)/((j+1)*(α+j)) * edge m α σ j

theorem edge_nonneg (m : ℕ) (α σ : ℝ) (hα : 0 < α) (hσ : -1 < σ) (j : ℕ) :
    0 ≤ edge m α σ j ∧ (m < j → edge m α σ j = 0) := by
  induction j with
  | zero => simp [edge]
  | succ j ih =>
    obtain ⟨h0, hz⟩ := ih
    rw [edge]
    rcases lt_trichotomy j m with h | h | h
    · refine ⟨?_, fun h' => by omega⟩
      have h1 : (j:ℝ)+1 ≤ m := by exact_mod_cast h
      have h2 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) h0
    · subst h; simp
    · rw [hz h]; simp

theorem ratio_le (m j : ℕ) (σ : ℝ) (hσ : -1 < σ) :
    ((m:ℝ)-j)*(m+σ+j) ≤ m*(m+σ) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · have h1 : (1:ℝ) ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (show (0:ℝ) ≤ j by linarith) (show (0:ℝ) ≤ j+σ by linarith)]

theorem coeff_rec (q : ℝ[X]) (α γ L : ℝ)
    (h : X*(1-X)*derivative (derivative q) + (C α - C γ*X)*derivative q + C L*q = 0) (j : ℕ) :
    ((j:ℝ)+1)*(α+j)*q.coeff (j+1) = -(L-j*(j-1)-γ*j)*q.coeff j := by
  have e1 : X*(1-X)*derivative (derivative q) + (C α - C γ*X)*derivative q + C L*q =
      X*derivative (derivative q) - X*(X*derivative (derivative q))
      + C α*derivative q - C γ*(X*derivative q) + C L*q := by ring
  have hc := congrArg (fun r => r.coeff j) h
  rw [e1] at hc
  rcases j with _ | _ | j
  · simp [coeff_derivative] at hc ⊢
    linear_combination hc
  · have e2 : (X*(X*derivative (derivative q))).coeff 1 = 0 := by
      rw [show (1:ℕ) = 0+1 from rfl, coeff_X_mul, coeff_X_mul_zero]
    simp [coeff_derivative, coeff_X_mul, e2] at hc ⊢
    linear_combination hc
  · simp [coeff_derivative, coeff_X_mul] at hc ⊢
    linear_combination hc

theorem coeff_edge (q : ℝ[X]) (m : ℕ) (α β : ℝ) (hα : 0 < α)
    (h : X*(1-X)*derivative (derivative q) + (C α - C (α+β)*X)*derivative q
      + C ((m:ℝ)*(m+α+β-1))*q = 0) (j : ℕ) :
    q.coeff j = (-1)^j * (q.coeff 0 * edge m α (α+β-1) j) := by
  induction j with
  | zero => simp [edge]
  | succ j ih =>
    have key : ((j:ℝ)+1)*(α+j)*q.coeff (j+1) = -(((m:ℝ)-j)*(m+(α+β-1)+j))*q.coeff j := by
      have := coeff_rec q α (α+β) _ h j
      linear_combination this
    have hpos : (0:ℝ) < ((j:ℝ)+1)*(α+j) := by positivity
    rw [edge]
    apply mul_left_cancel₀ hpos.ne'
    rw [key, ih, pow_succ]
    field_simp

theorem edge_bounds (q : ℝ[X]) (m : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : X*(1-X)*derivative (derivative q) + (C α - C (α+β)*X)*derivative q
      + C ((m:ℝ)*(m+α+β-1))*q = 0) (t : ℝ) (ht : 0 ≤ t)
    (hk : (m:ℝ)*(m+α+β-1)/α*t ≤ 1) :
    ∃ u w : ℝ, q.eval t = q.coeff 0 * u ∧ (derivative q).eval t = -(q.coeff 0 * w) ∧
      1 - (m:ℝ)*(m+α+β-1)/α*t ≤ u ∧ 0 ≤ w ∧ w ≤ (m:ℝ)*(m+α+β-1)/α := by
  set σ := α+β-1 with hσ
  have hσ1 : -1 < σ := by rw [hσ]; linarith
  have hκ : (m:ℝ)*(m+α+β-1) = m*(m+σ) := by rw [hσ]; ring
  rw [hκ] at hk ⊢
  have hn := fun j => (edge_nonneg m α σ hα hσ1 j).1
  -- the common ratio estimate
  have hr (j : ℕ) (d : ℝ) (hd : α ≤ d) : ((m:ℝ)-j)*(m+σ+j)/d*t ≤ 1 := by
    have hd0 : 0 < d := hα.trans_le hd
    rw [div_mul_eq_mul_div, div_le_one hd0]
    rw [div_mul_eq_mul_div, div_le_one hα] at hk
    nlinarith [mul_le_mul_of_nonneg_right (ratio_le m j σ hσ1) ht]
  let f := fun j => edge m α σ j * t^j
  let g := fun j : ℕ => ((j:ℝ)+1) * edge m α σ (j+1) * t^j
  have hf0 (j) : 0 ≤ f j := mul_nonneg (hn j) (pow_nonneg ht j)
  have hg0 (j) : 0 ≤ g j := mul_nonneg (mul_nonneg (by positivity) (hn _)) (pow_nonneg ht j)
  have hf1 (j) : f (j+1) ≤ f j := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have := hr j ((j+1)*(α+j)) (by nlinarith [mul_nonneg hj hj, mul_nonneg hj hα.le])
    have e : f (j+1) = (((m:ℝ)-j)*(m+σ+j)/((j+1)*(α+j))*t) * f j := by
      simp only [f, edge]; ring
    rw [e]
    exact mul_le_of_le_one_left (hf0 j) this
  have hg1 (j) : g (j+1) ≤ g j := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have := hr (j+1) ((j+1)*(α+(j+1))) (by nlinarith [mul_nonneg hj hj, mul_nonneg hj hα.le])
    push_cast at this
    have e : g (j+1) = (((m:ℝ)-(j+1))*(m+σ+(j+1))/((j+1)*(α+(j+1)))*t) * g j := by
      simp only [g]
      rw [edge.eq_2 m α σ (j+1)]
      push_cast
      have : (0:ℝ) < α+(j+1) := by positivity
      field_simp
      try ring
    rw [e]
    exact mul_le_of_le_one_left (hg0 j) this
  have hc := coeff_edge q m α β hα h
  set N := q.natDegree with hN
  have hq : q.eval t = q.coeff 0 * ∑ j ∈ range (N+1), (-1:ℝ)^j * f j := by
    rw [eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hc j]; simp only [f]; ring
  have hq' : (derivative q).eval t = -(q.coeff 0 * ∑ j ∈ range (N+1), (-1:ℝ)^j * g j) := by
    rw [eval_eq_sum_range' (show (derivative q).natDegree < N+1 from
      lt_of_le_of_lt (natDegree_derivative_le q) (by omega)), mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_derivative, hc (j+1)]; simp only [g]; ring
  refine ⟨_, _, hq, hq', ?_, (alt_sum _ g hg0 hg1).1, ?_⟩
  · have hs := (alt_sum N (fun j => f (j+1)) (fun j => hf0 _) (fun j => hf1 _)).2
    have he : ∑ j ∈ range (N+1), (-1:ℝ)^j * f j = f 0 - ∑ j ∈ range N, (-1:ℝ)^j * f (j+1) := by
      rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
      · simp
    rw [he]
    have e0 : f 0 = 1 := by simp [f, edge]
    have e1 : f 1 = (m:ℝ)*(m+σ)/α*t := by simp [f, edge]
    simp only [zero_add] at hs
    linarith
  · have e1 : g 0 = (m:ℝ)*(m+σ)/α := by simp [g, edge]
    rw [← e1]
    exact (alt_sum _ g hg0 hg1).2

/-- The differential operator on one term of the Jacobi sum. -/
theorem term_ode (i r : ℕ) (A B : ℝ) (x : ℝ) :
    x*(1-x)*(derivative (derivative ((X-1)^i * X^r : ℝ[X]))).eval x
      + (A-(A+B)*x)*(derivative ((X-1)^i * X^r : ℝ[X])).eval x
      + ((i+r:ℕ):ℝ)*(((i+r:ℕ):ℝ)+A+B-1)*((X-1)^i * X^r : ℝ[X]).eval x
    = r*(r-1+A)*((x-1)^i*x^(r-1)) - i*(i-1+B)*((x-1)^(i-1)*x^r) := by
  rcases i with _ | _ | i <;> rcases r with _ | _ | r <;>
    simp [derivative_mul, derivative_pow] <;> ring

theorem jacobi_ode (m : ℕ) (α β : ℝ) :
    X*(1-X)*derivative (derivative (shifted_jacobi_polynomial m α β))
      + (C (β+1) - C ((β+1)+(α+1))*X)*derivative (shifted_jacobi_polynomial m α β)
      + C ((m:ℝ)*(m+(β+1)+(α+1)-1))*shifted_jacobi_polynomial m α β = 0 := by
  apply Polynomial.funext
  intro x
  let v := fun s => Ring.choose ((m:ℝ)+α) (m-s) * Ring.choose ((m:ℝ)+β) s
  have hP : shifted_jacobi_polynomial m α β =
      ∑ s ∈ range (m+1), C (v s) * ((X-1)^s * X^(m-s)) := by
    unfold shifted_jacobi_polynomial
    exact sum_congr rfl fun s _ => by rw [mul_assoc]
  have hstep (s : ℕ) (hs : s < m) :
      v s * ((m-s:ℕ)*(((m-s:ℕ):ℝ)-1+(β+1))) = v (s+1) * (((s+1:ℕ):ℝ)*(((s+1:ℕ):ℝ)-1+(α+1))) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = s+1+r := ⟨m-(s+1), by omega⟩
    have e1 : s+1+r-s = r+1 := by omega
    have e2 : s+1+r-(s+1) = r := by omega
    have c1 (y : ℝ) (n : ℕ) : Ring.choose y (n+1) * ((n:ℝ)+1) = Ring.choose y n * (y-n) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul]
      simp [smeval_sub, smeval_X, smeval_natCast, Nat.factorial_succ]
      field_simp
    simp only [v]
    rw [e1, e2]
    have h1 := c1 (((s+1+r:ℕ):ℝ)+α) r
    have h2 := c1 (((s+1+r:ℕ):ℝ)+β) s
    push_cast at h1 h2 ⊢
    linear_combination (Ring.choose ((s:ℝ)+1+r+β) s)*((r:ℝ)+1+β)*h1
      - (Ring.choose ((s:ℝ)+1+r+α) r)*((s:ℝ)+1+α)*h2
  have hsum : (X*(1-X)*derivative (derivative (shifted_jacobi_polynomial m α β))
      + (C (β+1) - C ((β+1)+(α+1))*X)*derivative (shifted_jacobi_polynomial m α β)
      + C ((m:ℝ)*(m+(β+1)+(α+1)-1))*shifted_jacobi_polynomial m α β).eval x =
      ∑ s ∈ range (m+1), v s * (((m-s:ℕ):ℝ)*(((m-s:ℕ):ℝ)-1+(β+1))*((x-1)^s*x^(m-s-1))
        - s*((s:ℝ)-1+(α+1))*((x-1)^(s-1)*x^(m-s))) := by
    rw [hP]
    simp only [derivative_sum, derivative_C_mul, eval_add, eval_mul, eval_sub, eval_X, eval_one,
      eval_C, eval_finset_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s + (m-s) = m := by have := mem_range.1 hs; omega
    have := term_ode s (m-s) (β+1) (α+1) x
    rw [hs'] at this
    simp only [eval_mul] at this
    linear_combination (v s) * this
  rw [hsum, eval_zero]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_range_succ, sum_range_succ' (fun s => v s * (s*((s:ℝ)-1+(α+1))*((x-1)^(s-1)*x^(m-s))))]
  have : ∑ s ∈ range m, v s * (((m-s:ℕ):ℝ)*(((m-s:ℕ):ℝ)-1+(β+1))*((x-1)^s*x^(m-s-1))) =
      ∑ s ∈ range m, v (s+1) * (((s+1:ℕ):ℝ)*(((s+1:ℕ):ℝ)-1+(α+1))*((x-1)^(s+1-1)*x^(m-(s+1)))) := by
    refine sum_congr rfl fun s hs => ?_
    have h := hstep s (mem_range.1 hs)
    rw [show m-(s+1) = m-s-1 by omega, Nat.add_sub_cancel]
    linear_combination ((x-1)^s*x^(m-s-1)) * h
  rw [this]
  simp

theorem reflected_ode (P : ℝ[X]) (A B L : ℝ)
    (h : X*(1-X)*derivative (derivative P) + (C A - C (A+B)*X)*derivative P + C L*P = 0) :
    X*(1-X)*derivative (derivative (P.comp (1-X)))
      + (C B - C (B+A)*X)*derivative (P.comp (1-X)) + C L*P.comp (1-X) = 0 := by
  apply Polynomial.funext
  intro x
  have := congrArg (fun r => r.eval (1-x)) h
  simp [derivative_comp] at this ⊢
  linear_combination this

/-- Near `1` the Jacobi polynomial and its derivative have the same sign. -/
theorem same_sign_near_one (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (e : ℝ) (he : e = 0 ∨ e = 1) (x : ℝ) (hx : 1-1/(2*(m:ℝ)^2) ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (shifted_jacobi_polynomial m b (a-1+e)).eval x *
      (derivative (shifted_jacobi_polynomial m b (a-1+e))).eval x := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 0 ≤ e := by rcases he with h | h <;> rw [h] <;> norm_num
  have he1 : e ≤ 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have ho := reflected_ode _ _ _ _ (jacobi_ode m b (a-1+e))
  have ho' : X*(1-X)*derivative (derivative ((shifted_jacobi_polynomial m b (a-1+e)).comp (1-X)))
      + (C (b+1) - C ((b+1)+(a-1+e+1))*X)*derivative ((shifted_jacobi_polynomial m b (a-1+e)).comp (1-X))
      + C ((m:ℝ)*(m+(b+1)+(a-1+e+1)-1))*(shifted_jacobi_polynomial m b (a-1+e)).comp (1-X) = 0 := by
    rw [show (m:ℝ)+(b+1)+(a-1+e+1)-1 = m+(a-1+e+1)+(b+1)-1 by ring]; exact ho
  have hb : 0 < b := ha.trans_le hab
  have hk : (m:ℝ)*(m+(b+1)+(a-1+e+1)-1)/(b+1)*(1-x) ≤ 1 := by
    have h1 : 1-x ≤ 1/(2*(m:ℝ)^2) := by linarith
    have h2 : 0 ≤ (m:ℝ)*(m+(b+1)+(a-1+e+1)-1)/(b+1) := by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
    rw [div_mul_div_comm, mul_one, div_le_one (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ m by linarith) (show (0:ℝ) ≤ (m-1)*b by nlinarith), mul_le_mul_of_nonneg_left hab (show (0:ℝ) ≤ m by linarith), mul_le_mul_of_nonneg_left he1 (show (0:ℝ) ≤ m by linarith), mul_nonneg (show (0:ℝ) ≤ m by linarith) (show (0:ℝ) ≤ (m:ℝ)-1 by linarith)]
  obtain ⟨u, w, h1, h2, h3, h4, _⟩ := edge_bounds _ m (b+1) (a-1+e+1) (by linarith) (by linarith) ho'
    (1-x) (by linarith) hk
  simp [derivative_comp] at h1 h2
  rw [h1, h2]
  have hu : 0 ≤ u := by linarith
  set c := ((shifted_jacobi_polynomial m b (a-1+e)).comp (1-X)).coeff 0
  have : c*u*(c*w) = c^2*(u*w) := by ring
  rw [this]
  positivity

theorem even_formula (m : ℕ) (a b x : ℝ) :
    (jacobi_fisher_iterate a b (2*m) 1).eval x =
      2*x*(1-x)*((derivative (shifted_jacobi_polynomial m b (a-1+0))).eval x)^2
      + 2*x*((shifted_jacobi_polynomial m b (a-1+0)).eval x *
          (derivative (shifted_jacobi_polynomial m b (a-1+0))).eval x)
      + 2*m*(m-1)*((shifted_jacobi_polynomial m b (a-1+0)).eval x)^2 := by
  have h0 : jacobi_fisher_iterate a b (2*m) 0 = (shifted_jacobi_polynomial m b (a-1+0))^2 := by
    simp [jacobi_fisher_iterate]
  have ho := congrArg (fun r => r.eval x) (jacobi_ode m b (a-1+0))
  rw [jacobi_fisher_iterate, h0]
  generalize shifted_jacobi_polynomial m b (a-1+0) = P at *
  simp [derivative_pow, derivative_mul] at ho ⊢
  linear_combination 2*(P.eval x)*ho

theorem odd_formula (m : ℕ) (a b x : ℝ) :
    (jacobi_fisher_iterate a b (2*m+1) 1).eval x =
      2*x^2*(1-x)*((derivative (shifted_jacobi_polynomial m b (a-1+1))).eval x)^2
      + 2*x*((shifted_jacobi_polynomial m b (a-1+1)).eval x *
          (derivative (shifted_jacobi_polynomial m b (a-1+1))).eval x)
      + (a+2*m^2*x)*((shifted_jacobi_polynomial m b (a-1+1)).eval x)^2 := by
  have h0 : jacobi_fisher_iterate a b (2*m+1) 0 = X*(shifted_jacobi_polynomial m b (a-1+1))^2 := by
    have e1 : (2*m+1)%2 = 1 := by omega
    have e2 : (2*m+1)/2 = m := by omega
    rw [jacobi_fisher_iterate, e1, e2, pow_one, Nat.cast_one]
  have ho := congrArg (fun r => r.eval x) (jacobi_ode m b (a-1+1))
  rw [jacobi_fisher_iterate, h0]
  generalize shifted_jacobi_polynomial m b (a-1+1) = P at *
  simp [derivative_pow, derivative_mul] at ho ⊢
  linear_combination 2*x*(P.eval x)*ho

theorem even_nonneg (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ (jacobi_fisher_iterate a b (2*m) 1).eval x := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [even_formula]
  have hs := same_sign_near_one m hm a b ha hab 0 (Or.inl rfl) x
  generalize (shifted_jacobi_polynomial m b (a-1+0)).eval x = P at *
  generalize (derivative (shifted_jacobi_polynomial m b (a-1+0))).eval x = D at *
  have h1x : 0 ≤ 1-x := by linarith
  have hm1 : (0:ℝ) ≤ (m:ℝ)-1 := by linarith
  rcases le_total (1-1/(2*(m:ℝ)^2)) x with h | h
  · have := hs h hx1
    positivity
  · have hd : 1/(2*(m:ℝ)^2) ≤ 1-x := by linarith
    have hpos : 0 < 1-x := lt_of_lt_of_le (by positivity) hd
    have hk : 1 ≤ 4*(m:ℝ)*(m-1)*(1-x) := by
      have h4 : 1/(2*(m:ℝ)^2)*(2*(m:ℝ)^2) = 1 := by field_simp
      have h5 : 1 ≤ (1-x)*(2*(m:ℝ)^2) := by
        have := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*(m:ℝ)^2 by positivity)
        rwa [h4] at this
      nlinarith [mul_nonneg h1x (show (0:ℝ) ≤ (m:ℝ)*(m-2) by nlinarith)]
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 2*(1-x) by linarith)
    have e : 2*(1-x)*(2*x*(1-x)*D^2+2*x*(P*D)+2*m*(m-1)*P^2) =
      x*(2*(1-x)*D+P)^2 + (4*(m:ℝ)*(m-1)*(1-x)-x)*P^2 := by ring
    rw [e]
    have : 0 ≤ 4*(m:ℝ)*(m-1)*(1-x)-x := by linarith
    positivity

/-- The discriminant bound is a concave quadratic, so it holds between two good points. -/
theorem middle (a M x0 x1 x : ℝ) (hM : 0 < M) (h01 : x0 < x1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : 1 ≤ 2*(1-x0)*(a+2*M*x0)) (h1 : 1 ≤ 2*(1-x1)*(a+2*M*x1)) :
    1 ≤ 2*(1-x)*(a+2*M*x) := by
  have hp : 0 < x1-x0 := by linarith
  have e : (x1-x0)*(2*(1-x)*(a+2*M*x)-1) = (x1-x)*(2*(1-x0)*(a+2*M*x0)-1)
      + (x-x0)*(2*(1-x1)*(a+2*M*x1)-1) + 4*M*((x-x0)*(x1-x)*(x1-x0)) := by ring
  have : 0 ≤ (x1-x0)*(2*(1-x)*(a+2*M*x)-1) := by
    rw [e]
    have a1 : 0 ≤ x1-x := by linarith
    have a2 : 0 ≤ x-x0 := by linarith
    have a3 : 0 ≤ 2*(1-x0)*(a+2*M*x0)-1 := by linarith
    have a4 : 0 ≤ 2*(1-x1)*(a+2*M*x1)-1 := by linarith
    positivity
  have := nonneg_of_mul_nonneg_right this hp
  linarith

theorem quad_mid (x K P D : ℝ) (hx1 : x < 1) (hK : 1 ≤ 2*(1-x)*K) :
    0 ≤ 2*x^2*(1-x)*D^2 + 2*x*(P*D) + K*P^2 := by
  refine nonneg_of_mul_nonneg_right ?_ (show 0 < 2*(1-x) by linarith)
  have e : 2*(1-x)*(2*x^2*(1-x)*D^2+2*x*(P*D)+K*P^2) =
    (2*x*(1-x)*D+P)^2 + (2*(1-x)*K-1)*P^2 := by ring
  rw [e]
  have : 0 ≤ 2*(1-x)*K-1 := by linarith
  positivity

/-- The estimate at the left end, used only for `a < 1/2`. -/
theorem left_estimate (m a b x z : ℝ) (hm : 2 ≤ m) (ha : 1/4 ≤ a) (ha2 : a < 1/2) (hab : a ≤ b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1) (hx0 : 0 ≤ x) (hx : 40*m^2*x ≤ 11*(1-2*a))
    (hz : z*(a+1) = m*(m+a+b+1)*x) :
    0 ≤ z ∧ z < 1 ∧ 2*z ≤ (a+2*m^2*x)*(1-z) := by
  have hb : 0 < b := by linarith
  have hz0 : 0 ≤ z := by
    have : 0 ≤ z*(a+1) := by rw [hz]; positivity
    exact nonneg_of_mul_nonneg_left this (by linarith)
  set y := m^2*x with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : 40*y ≤ 11*(1-2*a) := by rw [hy]; linarith
  -- pass to `y = m²x`
  have h1 : 2*(z*(a+1)) ≤ (3+a+b)*y := by
    rw [hz, hy]
    nlinarith [mul_nonneg (mul_nonneg hx0 (show 0 ≤ m by linarith)) (mul_nonneg (show 0 ≤ m-2 by linarith) (show 0 ≤ a+b+1 by linarith))]
  -- normalised position
  obtain ⟨τ, hτ⟩ : ∃ τ, τ*(11*(1-2*a)) = 40*y :=
    ⟨40*y/(11*(1-2*a)), div_mul_cancel₀ _ (by linarith)⟩
  have hd : 0 < 11*(1-2*a) := by linarith
  have ht0 : 0 ≤ τ := nonneg_of_mul_nonneg_left (by rw [hτ]; positivity) hd
  have ht1 : τ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_lt_mul_of_pos_right h hd]
  have h2 : 80*(z*(a+1)) ≤ τ*(11*(2-a)) := by
    have : 40*((3+a+b)*y) ≤ τ*(11*(2-a)) := by
      have e : 40*((3+a+b)*y) = τ*(11*((3+a)*(1-2*a)+b*(1-2*a))) := by linear_combination -(3+a+b)*hτ
      rw [e]
      apply mul_le_mul_of_nonneg_left _ ht0
      nlinarith
    linarith
  have h3 : z*(51-2*a) ≤ τ*(11-2*a) := by
    have : 11*(2-a)*(51-2*a) ≤ 80*(a+1)*(11-2*a) := by nlinarith
    have hh : (80*(a+1))*(z*(51-2*a)) ≤ (80*(a+1))*(τ*(11-2*a)) := by
      calc (80*(a+1))*(z*(51-2*a)) = (80*(z*(a+1)))*(51-2*a) := by ring
        _ ≤ τ*(11*(2-a))*(51-2*a) := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = τ*(11*(2-a)*(51-2*a)) := by ring
        _ ≤ τ*(80*(a+1)*(11-2*a)) := mul_le_mul_of_nonneg_left this ht0
        _ = _ := by ring
    exact le_of_mul_le_mul_left hh (by positivity)
  have h4 : z ≤ τ/4 := by nlinarith
  refine ⟨hz0, by linarith, ?_⟩
  have e : a+2*m^2*x = a + τ*(11*(1-2*a)/20) := by rw [mul_assoc, ← hy]; linarith
  rw [e]
  -- `K (1-z) ≥ 2z` at `τ = 1` reads `z (51-2a) ≤ 11-2a`
  have hK : 0 ≤ a + τ*(11*(1-2*a)/20) := by positivity
  have : z*(51-2*a) * (a + τ*(11*(1-2*a)/20) + 2) ≤ (a + τ*(11*(1-2*a)/20))*(51-2*a) := by
    refine (mul_le_mul_of_nonneg_right h3 (by linarith)).trans ?_
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (show 0 ≤ 1-2*a by linarith), mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (mul_nonneg (show 0 ≤ 1-2*a by linarith) (show 0 ≤ a by linarith))]
  nlinarith

theorem odd_nonneg (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ (jacobi_fisher_iterate a b (2*m+1) 1).eval x := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := ha.trans_le hab
  have ha4 : 1/4 ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ 1-2*a by linarith)]
  rw [odd_formula]
  have hs := same_sign_near_one m hm a b ha hab 1 (Or.inr rfl) x
  have h1x : 0 ≤ 1-x := by linarith
  have hM : (4:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  rcases le_total (1-1/(2*(m:ℝ)^2)) x with h | h
  · have := hs h hx1
    generalize (shifted_jacobi_polynomial m b (a-1+1)).eval x = P at *
    generalize (derivative (shifted_jacobi_polynomial m b (a-1+1))).eval x = D at *
    positivity
  have hd : 0 < 1/(2*(m:ℝ)^2) := by positivity
  have hd8 : 1/(2*(m:ℝ)^2) ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hright : 1 ≤ 2*(1-(1-1/(2*(m:ℝ)^2)))*(a+2*(m:ℝ)^2*(1-1/(2*(m:ℝ)^2))) := by
    have e : 2*(1-(1-1/(2*(m:ℝ)^2)))*(a+2*(m:ℝ)^2*(1-1/(2*(m:ℝ)^2))) = (a-1+2*(m:ℝ)^2)/(m:ℝ)^2 := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  rcases le_or_gt (1/2) a with ha2 | ha2
  · exact quad_mid x _ _ _ (by linarith)
      (middle a ((m:ℝ)^2) 0 _ x (by positivity) (by linarith) hx0 h (by linarith) hright)
  · rcases le_total (11*(1-2*a)/(40*(m:ℝ)^2)) x with hl | hl
    · have hmm : 40*(m:ℝ)^2*(11*(1-2*a)/(40*(m:ℝ)^2)) = 11*(1-2*a) := by field_simp
      generalize hX : 11*(1-2*a)/(40*(m:ℝ)^2) = X0 at hl hmm
      have hX0 : X0 ≤ 11*(1-2*a)/160 := by
        rw [← hX]
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      refine quad_mid x _ _ _ (by linarith)
        (middle a ((m:ℝ)^2) X0 _ x (by positivity) (by linarith) hl h ?_ hright)
      have : a+2*(m:ℝ)^2*X0 = (11-2*a)/20 := by linarith
      rw [this]
      nlinarith
    · have hx' : 40*(m:ℝ)^2*x ≤ 11*(1-2*a) := by
        rw [le_div_iff₀ (by positivity)] at hl; linarith
      have hz : (m:ℝ)*(m+a+b+1)*x/(a+1)*(a+1) = m*(m+a+b+1)*x := div_mul_cancel₀ _ (by linarith)
      obtain ⟨z0, z1, z2⟩ := left_estimate m a b x _ hm' ha4 ha2 hab hc hx0 hx' hz
      have hk : (m:ℝ)*(m+(a-1+1+1)+(b+1)-1)/(a-1+1+1) * x = (m:ℝ)*(m+a+b+1)*x/(a+1) := by
        rw [show (m:ℝ)+(a-1+1+1)+(b+1)-1 = m+a+b+1 by ring, show a-1+1+1 = a+1 by ring]; ring
      obtain ⟨u, w, h1, h2, h3, h4, h5⟩ := edge_bounds _ m (a-1+1+1) (b+1) (by linarith)
        (by linarith) (jacobi_ode m b (a-1+1)) x hx0 (by rw [hk]; exact z1.le)
      rw [hk] at h3
      have h6 := mul_le_mul_of_nonneg_right h5 hx0
      rw [hk] at h6
      rw [h1, h2]
      generalize (shifted_jacobi_polynomial m b (a-1+1)).coeff 0 = c at *
      generalize (m:ℝ)*(m+a+b+1)*x/(a+1) = z at *
      have hu : 0 ≤ u := by linarith
      have hK : 0 ≤ a+2*(m:ℝ)^2*x := by positivity
      have h7 : 2*(w*x) ≤ (a+2*(m:ℝ)^2*x)*u := by
        have := mul_le_mul_of_nonneg_left h3 hK
        linarith
      have e : 2*x^2*(1-x)*(-(c*w))^2 + 2*x*(c*u*(-(c*w))) + (a+2*(m:ℝ)^2*x)*(c*u)^2 =
        c^2*(2*x^2*(1-x)*w^2 + u*((a+2*(m:ℝ)^2*x)*u - 2*(w*x))) := by ring
      rw [e]
      have : 0 ≤ (a+2*(m:ℝ)^2*x)*u - 2*(w*x) := by linarith
      positivity

end JacobiFirstIterate

theorem jacobi_fisher_first_iterate_iff_cubic (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∀ p : ℕ, 2 ≤ p → ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b p 1).eval x) ↔
      0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
  have hb : 0 < b := ha.trans_le hab
  constructor
  · intro h
    have hA : 0 < (a+b+2)*(a^2+a*b+2*a+4*b+4) := by positivity
    have hv := h 3 (by norm_num) ((a+1)^2*(a+b+1)/((a+b+2)*(a^2+a*b+2*a+4*b+4)))
      ⟨by positivity, by rw [div_le_one hA]; nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos ha ha) hb, sq_nonneg b, sq_nonneg a]⟩
    have e (x : ℝ) : (jacobi_fisher_iterate a b 3 1).eval x =
        (a+b+2)*(a^2+a*b+2*a+4*b+4)*x^2 - 2*(a+1)^2*(a+b+1)*x + a*(a+1)^2 := by
      refine (JacobiFirstIterate.odd_formula 1 a b x).trans ?_
      simp [shifted_jacobi_polynomial, Finset.sum_range_succ, Ring.choose_one_right]
      ring
    rw [e] at hv
    generalize hy : (a+1)^2*(a+b+1)/((a+b+2)*(a^2+a*b+2*a+4*b+4)) = y at hv
    have hk : (a+b+2)*(a^2+a*b+2*a+4*b+4)*y = (a+1)^2*(a+b+1) := by
      rw [← hy]; exact mul_div_cancel₀ _ hA.ne'
    have h2 := mul_nonneg hA.le hv
    have h3 : 0 ≤ ((a+1)^2*(b+1))*(2*a^2+2*a*b+4*a-b-1) := by
      have e2 : (a+b+2)*(a^2+a*b+2*a+4*b+4)*((a+b+2)*(a^2+a*b+2*a+4*b+4)*y^2
          - 2*(a+1)^2*(a+b+1)*y + a*(a+1)^2) =
          ((a+b+2)*(a^2+a*b+2*a+4*b+4)*y - (a+1)^2*(a+b+1))^2
            + ((a+1)^2*(b+1))*(2*a^2+2*a*b+4*a-b-1) := by ring
      rw [e2, hk, sub_self] at h2
      linarith
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  · intro hc p hp x hx
    rcases Nat.even_or_odd' p with ⟨m, h | h⟩
    · subst h
      rcases Nat.lt_or_ge m 2 with hm | hm
      · obtain rfl : m = 1 := by omega
        exact jacobi_fisher_order_two_nonneg a b ha hb 1 (by norm_num) x hx
      · exact JacobiFirstIterate.even_nonneg m hm a b ha hab x hx.1 hx.2
    · subst h
      rcases Nat.lt_or_ge m 2 with hm | hm
      · obtain rfl : m = 1 := by omega
        exact (jacobi_fisher_order_three_iff a b ha hb).2 hc 1 (by norm_num) x hx
      · exact JacobiFirstIterate.odd_nonneg m hm a b ha hab hc x hx.1 hx.2

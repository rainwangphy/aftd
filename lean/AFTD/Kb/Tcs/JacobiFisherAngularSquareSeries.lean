import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularKernel
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_angular_square_series

Topic: combinatorics   Node: 373b35b621d9

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Derive the third-order polynomial equation of the square from the reflected second-order equation. Its coefficient recurrence identifies the terminating series with a positive normalization of the initial Jacobi square at 1−y.

For real L≥1, every natural n and y≤1, the degree-n terminating series with coefficients G(L,n,j) is nonnegative. Its upper parameters are −n,n+2L,L and its lower parameters L+1/2,2L.
-/

open Finset Polynomial JacobiFirstIterate
namespace JFAng
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

def E (a : ℝ) (f : ℝ[X]) := X*derivative f+C a*f
lemma Ec (a : ℝ) (f : ℝ[X]) (j : ℕ) :
    (E a f).coeff j = ((j:ℝ)+a)*f.coeff j := by
  rw [E,coeff_add,JF.euler_coeff,coeff_C_mul]
  ring
def eq3 (n L : ℝ) (g : ℝ[X]) :=
    E (2*L-1) (E (L-1/2) (E 0 g)) =
      X*E L (E (n+2*L) (E (-n) g))

lemma eq3P (m L : ℝ) (e : ℕ) (he : e=0 ∨ e=1) (p : ℝ[X])
    (h : X*(1-X)*derivative (derivative p) +
      (C (L+1/2)-C (L+1+e)*X)*derivative p+C (m*(m+L+e))*p=0) :
    eq3 (2*m+e) L ((1-X)^e*p^2) := by
  unfold eq3
  apply Polynomial.funext
  intro x
  have dh := congrArg derivative h
  have a := congrArg (fun f : ℝ[X] => f.eval x) h
  have b := congrArg (fun f : ℝ[X] => f.eval x) dh
  clear h dh
  rcases he with rfl|rfl <;>
    simp [E,sq,derivative_mul] at a b ⊢
  · linear_combination (2*x^2*p.eval x)*b +
      (2*x*(3*x*(derivative p).eval x+2*L*p.eval x))*a
  · linear_combination (2*x^2*p.eval x*(1-x))*b +
      (2*x*((1-x)*(3*x*(derivative p).eval x+2*L*p.eval x)-2*x*p.eval x))*a

def R (L : ℝ) (n k : ℕ) := (jacobi_fisher_iterate (1/2) (L-1/2) n k).comp (1-X)
lemma req3 (L : ℝ) (n : ℕ) : eq3 n L (R L n 0) := by
  let e := n%2
  let m := n/2
  let p := shifted_jacobi_polynomial m (L-1/2) (1/2-1+e)
  have h := reflected_ode p _ _ _ (jacobi_ode m (L-1/2) (1/2-1+e))
  rw [show L-1/2+1=L+1/2 by ring,show L+1/2+(1/2-1+e+1)=L+1+e by ring,
    show (m:ℝ)+(1/2-1+e+1)+(L+1/2)-1=m+L+e by ring] at h
  have z := eq3P m L e (by unfold e; omega) _ h
  rw [show 2*(m:ℝ)+e=n by exact_mod_cast (show 2*m+e=n by unfold m e;omega)] at z
  unfold R
  rw [jacobi_fisher_iterate,mul_comp,pow_comp,pow_comp,X_comp]
  exact z

lemma rpos {L : ℝ} (hl : 1≤L) (n : ℕ) : 0<(R L n 0).coeff 0 := by
  have h : (shifted_jacobi_polynomial (n/2) (L-1/2) (1/2-1+(n%2:ℕ))).eval 1 =
      Ring.choose (↑(n/2:ℕ)+(L-1/2)) (n/2) := by
    unfold shifted_jacobi_polynomial
    rw [eval_finsetSum,sum_eq_single 0]
    · simp
    · intro i _ ne; simp [zero_pow ne]
    simp
  rw [R,coeff_zero_eq_eval_zero,eval_comp,jacobi_fisher_iterate]
  simp only [eval_sub,eval_one,eval_X,sub_zero,eval_mul,eval_pow,one_pow,one_mul,h]
  exact pow_pos (JF.pos_choose _ _ (by linarith)) _

lemma chooseStep (n j : ℕ) :
    (n.choose (j+1):ℝ)*(j+1:ℝ)=(n.choose j:ℝ)*(n-(j:ℝ)) := by
  rcases le_or_gt j n with h|h
  · rw [←Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (show n<j+1 by omega)]
  simp

def G (L : ℝ) (n j : ℕ) :=
  (n.choose j:ℝ)*((-1:ℝ)^j*r (n+2*L) j/r (L+1/2) j*(r L j/r (2*L) j))

lemma gcoeff {L : ℝ} (hl : 0<L) (n j : ℕ) :
    (R L n 0).coeff j = (R L n 0).coeff 0 * G L n j := by
  induction j with
  | zero => simp [G]
  | succ j ih =>
    have h := congrArg (fun f : ℝ[X] => f.coeff (j+1)) (req3 L n)
    simp only [coeff_X_mul,Ec,Nat.cast_add,Nat.cast_one,ih] at h
    have u := rp (show 0<L+1/2 by positivity) j
    have v := rp (show 0<2*L by positivity) j
    have d : (0:ℝ)<(j+1+(2*L-1))*(j+1+(L-1/2))*(j+1+0) := by
      have z : (0:ℝ)≤j := by positivity
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    apply mul_left_cancel₀ d.ne'
    simp only [mul_assoc] at h ⊢
    rw [h]
    unfold G
    rw [pow_succ,rl,rl (L+1/2),rl L,rl (2*L)]
    have ch : (n.choose (j+1):ℝ)=n.choose j*(n-(j:ℝ))/(j+1:ℝ) := by
      exact (eq_div_iff (by positivity)).mpr (chooseStep n j)
    rw [ch]
    field_simp
    ring

lemma evalsum (f : ℝ[X]) (n : ℕ) (hn : f.natDegree ≤ n) (y : ℝ) :
    f.eval y = ∑ j ∈ range (n+1), f.coeff j*y^j := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < n+1 by omega)]
  rw [eval_finsetSum]
  simp
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_square_series {L : ℝ} (hl : 1≤L) (n : ℕ) (y : ℝ) (hy : y≤1) :
    0 ≤ ∑ j ∈ range (n+1), G L n j*y^j := by
  have hl' : 0<L := by linarith
  have d : (R L n 0).natDegree ≤ n := by
    rw [R,jacobi_fisher_iterate]
    apply natDegree_comp_le.trans
    apply le_trans (b:=n*1) _ (by simp)
    refine Nat.mul_le_mul ?_ (show (1-X:ℝ[X]).natDegree≤1 from
      (natDegree_sub_le _ _).trans (by simp))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_pow,natDegree_X]
    have := JF.upper (n/2) (L-1/2) (1/2-1+↑(n%2:ℕ))
    omega
  have z : 0 ≤ (R L n 0).eval y := by
    simp only [R,eval_comp,jacobi_fisher_iterate,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hy) _) (sq_nonneg _)
  rw [evalsum _ n d] at z
  apply nonneg_of_mul_nonneg_right _ (rpos hl n)
  rw [mul_sum]
  refine z.trans (le_of_eq (sum_congr rfl ?_))
  intro j _
  rw [gcoeff hl' n j,mul_assoc]

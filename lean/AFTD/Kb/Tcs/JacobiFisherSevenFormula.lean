import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherOrderFourNonneg
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# jacobi_fisher_seven_formula

Topic: combinatorics   Node: abefe7950d2d

Provenance: helper lemma. OP-3727. A two-parameter iterate problem motivated by arXiv:2612.17520, Section 4. Expand six times the initial Jacobi factor in x and 1−x, square and multiply by x. Lower the coefficient vector three times using the two adjacent terms contributing to each coefficient.

Twice the third iterate of the order-seven Jacobi square at real parameters a,b and argument x is the binary quartic JFSeven.form evaluated at (x,1−x), with coefficients aa, bb, cc, dd and ee.
-/

open Polynomial
namespace JFSeven
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

def a0 (a b : ℝ) := 3*a^3*b^2+31*a^3*b+70*a^3+3*a^2*b^3+108*a^2*b^2+639*a^2*b+1050*a^2+
    75*a*b^3+993*a*b^2+4016*a*b+5180*a+268*b^3+2508*b^2+7904*b+8400
def b0 (a b : ℝ) := 3*a^2*b+13*a^2+3*a*b^2+51*a*b+138*a+36*b^2+240*b+404
def c0 (a b : ℝ) := 3*a^2*b+5*a^2+3*a*b^2+23*a*b+30*a+16*b^2+84*b+100
def d0 (a b : ℝ) := 3*a*b+7*a+3*b^2+9*b-2
def e0 (a b : ℝ) := 3*a*b+19*a+3*b^2+21*b+46
def aa (a b : ℝ) := (b+1)*(b+2)*(b+3)*a0 a b
def bb (a b : ℝ) := -4*(a+3)^2*(b+1)*(b+2)*(b+3)*b0 a b
def cc (a b : ℝ) := 6*(a+2)*(a+3)^2*(b+2)*(b+3)*c0 a b
def dd (a b : ℝ) := -4*(a+1)*(a+2)^2*(a+3)^2*(b+3)*d0 a b
def ee (a b : ℝ) := a*(a+1)*(a+2)^2*(a+3)^2*e0 a b
def form (a b x y : ℝ) := aa a b*x^4+bb a b*x^3*y+cc a b*x^2*y^2+dd a b*x*y^3+ee a b*y^4

lemma choose3 (r : ℝ) : Ring.choose r 3=r*(r-1)*(r-2)/6 := by
  have h : descPochhammer ℤ 3=X^3-3*X^2+2*X := by
    simp [descPochhammer_succ_right];ring
  rw [Ring.choose_eq_smul,h]
  simp [smeval_add,smeval_sub,smeval_mul,smeval_X_pow,smeval_X,Nat.factorial]
  have o (n : ℕ) : (n:ℤ[X]).smeval r = (n:ℝ) := by
    rw [smeval_natCast];simp
  have o2 := o 2
  have o3 := o 3
  norm_num at o2 o3
  rw [o2,o3]
  ring

def v (a b : ℝ) : ℕ → ℝ
  | 0 => (b+1)*(b+2)*(b+3)
  | 1 => -3*(a+3)*(b+2)*(b+3)
  | 2 => 3*(a+2)*(a+3)*(b+3)
  | _ => -(a+1)*(a+2)*(a+3)
def start (a b : ℝ) : ℕ → ℝ
  | 0 => v a b 0*v a b 0
  | 1 => v a b 0*v a b 1+v a b 1*v a b 0
  | 2 => v a b 0*v a b 2+v a b 1*v a b 1+v a b 2*v a b 0
  | 3 => v a b 0*v a b 3+v a b 1*v a b 2+v a b 2*v a b 1+v a b 3*v a b 0
  | 4 => v a b 1*v a b 3+v a b 2*v a b 2+v a b 3*v a b 1
  | 5 => v a b 2*v a b 3+v a b 3*v a b 2
  | 6 => v a b 3*v a b 3
  | _ => 0
def row (n : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (v j)*X^(n-j)*(1-X)^j
def down (a b n : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  (n-i)*(a+n-i-1)*v i+(i+1)*(b+i)*v (i+1)

lemma first (a b : ℝ) : C 36 * jacobi_fisher_iterate a b 7 0=row 7 (start a b) := by
  apply Polynomial.funext
  intro x
  norm_num [row,jacobi_fisher_iterate,shifted_jacobi_polynomial,Finset.sum_range_succ,
    Ring.choose_zero_right,Ring.choose_one_right,JacobiFisherQuartic.choose_two',choose3,start,v]
  ring

lemma step0 (a b : ℝ) (v : ℕ → ℝ)
    (e : C 36 * jacobi_fisher_iterate a b 7 0=row 7 v) :
    C 36 * jacobi_fisher_iterate a b 7 1=row 6 (down a b 7 v) := by
  change C 36*(JF.Q a b (↑(7:ℕ)-↑(0:ℕ)) (jacobi_fisher_iterate a b 7 0))=_
  rw [show ∀ (n : ℝ) (f : ℝ[X]), C 36*JF.Q a b n f=JF.Q a b n (C 36*f) by
    intro n f;simp [JF.Q,JF.L,derivative_mul];ring,e]
  apply Polynomial.funext
  intro x
  norm_num [row,down,Finset.sum_range_succ,JF.Q,JF.L,JF.σ,JF.τ,derivative_mul,derivative_pow]
  ring

lemma step1 (a b : ℝ) (v : ℕ → ℝ)
    (e : C 36 * jacobi_fisher_iterate a b 7 1=row 6 v) :
    C 36 * jacobi_fisher_iterate a b 7 2=row 5 (down a b 6 v) := by
  change C 36*(JF.Q a b (↑(7:ℕ)-↑(1:ℕ)) (jacobi_fisher_iterate a b 7 1))=_
  rw [show ∀ (n : ℝ) (f : ℝ[X]), C 36*JF.Q a b n f=JF.Q a b n (C 36*f) by
    intro n f;simp [JF.Q,JF.L,derivative_mul];ring,e]
  apply Polynomial.funext
  intro x
  norm_num [row,down,Finset.sum_range_succ,JF.Q,JF.L,JF.σ,JF.τ,derivative_mul,derivative_pow]
  ring

lemma step2 (a b : ℝ) (v : ℕ → ℝ)
    (e : C 36 * jacobi_fisher_iterate a b 7 2=row 5 v) :
    C 36 * jacobi_fisher_iterate a b 7 3=row 4 (down a b 5 v) := by
  change C 36*(JF.Q a b (↑(7:ℕ)-↑(2:ℕ)) (jacobi_fisher_iterate a b 7 2))=_
  rw [show ∀ (n : ℝ) (f : ℝ[X]), C 36*JF.Q a b n f=JF.Q a b n (C 36*f) by
    intro n f;simp [JF.Q,JF.L,derivative_mul];ring,e]
  apply Polynomial.funext
  intro x
  norm_num [row,down,Finset.sum_range_succ,JF.Q,JF.L,JF.σ,JF.τ,derivative_mul,derivative_pow]
  ring

end
end JFSeven
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

theorem jacobi_fisher_seven_formula (a b x : ℝ) :
    2*(jacobi_fisher_iterate a b 7 3).eval x=JFSeven.form a b x (1-x) := by
  have h := JFSeven.step2 a b _ (JFSeven.step1 a b _ (JFSeven.step0 a b _ (JFSeven.first a b)))
  have v := congrArg (fun f : ℝ[X] => f.eval x) h
  norm_num [JFSeven.row,Finset.sum_range_succ,JFSeven.down,JFSeven.start,JFSeven.v] at v
  unfold JFSeven.form JFSeven.aa JFSeven.bb JFSeven.cc JFSeven.dd JFSeven.ee
    JFSeven.a0 JFSeven.b0 JFSeven.c0 JFSeven.d0 JFSeven.e0
  linear_combination v/18

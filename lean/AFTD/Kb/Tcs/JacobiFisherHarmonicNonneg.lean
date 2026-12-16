import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit

/-!
# jacobi_fisher_harmonic_nonneg

Topic: combinatorics   Node: 9c7a7234bde7

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Induct on the number of lowerings. Each square splits into neighbors with nonnegative coefficients, and each new factor is killed by the corresponding operator.

For real a,b≥1/2, natural i,j, real m and a polynomial killed by Q at a+i,b+j,m, the square times X^i(1−X)^j is nonnegative on [0,1] after every number of lowerings from degree 2m+i+j with parameters a,b.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1600000
def rep (a b : ℝ) : ℕ → ℝ → ℝ[X] → ℝ[X]
  | 0, _, f => f
  | k+1, m, f => rep a b k (m-1) (Q a b m f)
lemma rep0 (a b : ℝ) (k : ℕ) (n : ℝ) : rep a b k n 0=0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k h => simp [rep,Q,L,h]
lemma repadd (a b : ℝ) (k : ℕ) (n : ℝ) (f g : ℝ[X]) :
    rep a b k n (f+g)=rep a b k n f+rep a b k n g := by
  induction k generalizing n f g with
  | zero => rfl
  | succ k h =>
    simp only [rep,show Q a b n (f+g)=Q a b n f+Q a b n g by simp [Q,L];ring,h]
lemma repmul (a b : ℝ) (k : ℕ) (n c : ℝ) (f : ℝ[X]) :
    rep a b k n (C c*f)=C c*rep a b k n f := by
  induction k generalizing n f with
  | zero => rfl
  | succ k h =>
    simp only [rep,show Q a b n (C c*f)=C c*Q a b n f by simp [Q,L,derivative_mul];ring,h]

end
end JFWing
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_harmonic_nonneg (a b : ℝ) (ha : 1/2≤a) (hb : 1/2≤b)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k i j : ℕ) (m : ℝ) (f : ℝ[X])
    (e : Q (a+i) (b+j) m f=0) :
    0 ≤ (JFWing.rep a b k (2*m+i+j) (JFWing.term i j f)).eval x := by
  induction k generalizing i j m f with
  | zero =>
    have l := hx.1
    have r := sub_nonneg.mpr hx.2
    simp only [JFWing.rep,JFWing.term,JFWing.Y,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
    positivity
  | succ k h =>
    rw [JFWing.rep,jacobi_fisher_harmonic_split _ _ ha hb _ _ _ _ e]
    simp only [JFWing.repadd,JFWing.repmul,eval_add,eval_mul,eval_C]
    obtain ⟨pa,ua⟩ := JFWing.wle ha i
    obtain ⟨pb,ub⟩ := JFWing.wle hb j
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ua) ?_) ?_)
      (mul_nonneg (sub_nonneg.mpr ub) ?_)) ?_
    · rw [show 2*m+↑i+↑j-1=2*(m-1)+↑(i+1:ℕ)+↑j by push_cast;ring]
      apply h
      rw [Nat.cast_succ,←add_assoc,←JFWing.ucomm,e]
      simp [JFWing.U]
    · cases i with
      | zero => simp [JFWing.w]
      | succ i =>
        apply mul_nonneg pa
        rw [Nat.add_sub_cancel, Nat.cast_succ,show 2*m+(↑i+1)+↑j-1=2*m+↑i+↑j by ring,
          show a+(↑i+1)-1=a+i by ring]
        apply h
        rw [JFWing.xcomm]
        rw [Nat.cast_succ,←add_assoc] at e
        rw [e]
        simp [JFWing.U]
    · rw [show 2*m+↑i+↑j-1=2*(m-1)+↑i+↑(j+1:ℕ) by push_cast;ring]
      apply h
      rw [Nat.cast_succ,←add_assoc b,←commute,e]
      simp [R]
    cases j with
    | zero => simp [JFWing.w]
    | succ j =>
      apply mul_nonneg pb
      rw [Nat.add_sub_cancel, Nat.cast_succ,show 2*m+↑i+(↑j+1)-1=2*m+↑i+↑j by ring,
        show b+(↑j+1)-1=b+j by ring]
      apply h
      rw [Nat.cast_succ,←add_assoc b] at e
      rw [JFWing.ycomm,e]
      simp [R]

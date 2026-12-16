import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherHarmonicGrowth
import AFTD.Kb.Tcs.JacobiFisherHarmonicEnergy
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_harmonic_product_bound

Topic: combinatorics   Node: 71e0073ba78e

Provenance: helper lemma. OP-3727. Bound on the Jacobi iterates motivated by arXiv:2612.17520, Section 4. Induct on r using the product rule. A derivative on a factor increases l by one, and a derivative on the second power increases l by two. The coefficient of the shifted second derivative square in the harmonic decomposition is at least one. The initial estimate follows by multiplying two growth estimates.

If a≥1/2, b≥1, K,q>0, 0<x<1 and 50K²≤(1−x)q², take two harmonic factors with first parameter a+i, second parameters b+j_D,b+j_E and remaining derivative counts r_D,r_E. For j≤K, j_D+j_E=2j+l, r_D+r_E=2r+l, r≤min(r_D,r_E), twice (2K)^r(5K)^l times the absolute rth homogeneous V derivative of X^i(1−X)^j times their product at x is bounded by the sum of their lowered square values.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1900000
variable {a b x q K : ℝ} {i : ℕ}
def takeR : ℕ → ℝ → ℝ[X] → ℝ[X]
  | 0, _, f => f
  | n+1, p, f => takeR n (p-1) (R p f)
lemma tadd (r : ℕ) (n : ℝ) (f g : ℝ[X]) :
    takeR r n (f+g)=takeR r n f+takeR r n g := by
  induction r generalizing n f g with
  | zero => rfl
  | succ r h =>
    simp only [takeR,show R n (f+g)=R n f+R n g by simp [R];ring,h]
lemma tmul (r : ℕ) (n c : ℝ) (f : ℝ[X]) :
    takeR r n (C c*f)=C c*takeR r n f := by
  induction r generalizing n f with
  | zero => rfl
  | succ r h =>
    simp only [takeR,show R n (C c*f)=C c*R n f by simp [R,derivative_mul];ring,h]

def prod (D E : Data a b q i) (j : ℕ) := X^i*Y^j*D.f*E.f
lemma prodnext (D E : Data a b q i) (j r : ℕ)
    (d : 1≤D.r) (e : 1≤E.r) (t : D.j+E.j+2*r=D.r+E.r+2*j) :
    R (q+r) (prod D E j)=C (↑j:ℝ)*prod D E (j-1)+prod (D.next d) E j+prod D (E.next e) j := by
  have h : q+r=↑i+j+D.m+E.m := by
    have t' : (D.j:ℝ)+E.j+2*r=D.r+(E.r:ℝ)+2*j := by exact_mod_cast t
    linarith only [D.deg,E.deg,t']
  have xx (n : ℕ) : R n (X^n)=0 := by
    induction n with
    | zero => simp [R]
    | succ n h =>
      rw [pow_succ,Nat.cast_succ,Rmul,h]
      simp [R]
  have yy : R j (Y^j)=C (↑j:ℝ)*Y^(j-1) := by
    cases j with
    | zero => simp [R]
    | succ j =>
      rw [Nat.add_sub_cancel]
      simp only [R,Y,derivative_pow,Nat.add_sub_cancel,derivative_sub,derivative_one,derivative_X,Nat.cast_succ,map_add,map_one,map_natCast]
      rw [pow_succ]
      ring
  unfold prod
  rw [h,Rmul,Rmul,Rmul,xx,yy]
  simp only [Data.next]
  ring

lemma basebd (D E : Data a b q i) (ha : 1/2≤a) (hb : 1≤b)
    (hx : 0<x) (hy : x<1) (pq : 0<q) (size : 2*K^2≤(1-x)*q^2)
    (j l : ℕ) (h : D.j+E.j=2*j+l) (t : D.r+E.r=l) :
    2*K^l*|(prod D E j).eval x|≤D.vol x+E.vol x := by
  have px := sub_pos.mpr hy
  have pd := D.pos ha hb hx hy
  have pe := E.pos ha hb hx hy
  have p := jacobi_fisher_harmonic_energy D ha hb hx hy pq size
  have s := jacobi_fisher_harmonic_energy E ha hb hx hy pq size
  have pn : 0≤(K^2)^E.r*(term i E.j E.f).eval x := by
    simp [term,Y];positivity
  have c := mul_le_mul p s pn (by positivity)
  have h2 : (K^l*|(prod D E j).eval x|)^2 ≤ D.vol x*E.vol x := by
    apply le_of_mul_le_mul_left _ (pow_pos px l)
    simp only [prod,term,Y,eval_mul,eval_pow,eval_sub,eval_X,eval_one,mul_pow,sq_abs] at c ⊢
    have u : (1-x)^D.j*(1-x)^E.j=((1-x)^j)^2*(1-x)^l := by
      rw [←pow_add,h,pow_add,mul_comm 2, pow_mul]
    rw [show (1-x)^l=(1-x)^D.r*(1-x)^E.r by rw [←pow_add,t]] at u ⊢
    rw [show (K^l)^2=(K^2)^D.r*(K^2)^E.r by rw [←pow_add,t,←pow_mul,←pow_mul,mul_comm]]
    linear_combination c - ((K^2)^D.r*(K^2)^E.r*(x^i)^2*(D.f.eval x)^2*(E.f.eval x)^2)*u
  by_contra! g
  nlinarith only [h2,g,sq_nonneg (D.vol x-E.vol x),
    mul_pos (show 0<2*K^l*|(prod D E j).eval x|-(D.vol x+E.vol x) by linarith)
      (show 0<2*K^l*|(prod D E j).eval x|+(D.vol x+E.vol x) by linarith)]

lemma triangle (A B C M N W K j : ℝ) (p : 0<W) (pk : 0<K) (pj : 0≤j)
    (u : 2*K*(j+2*(5*K))≤(5*K)^2)
    (h : j=0 ∨ W*(5*K)^2*|A|≤M+N) (hb : W*(5*K)*|B|≤M+N)
    (hc : W*(5*K)*|C|≤M+N) :
    W*(2*K)*|j*A+B+C| ≤ M+N := by
  have m : 0≤M+N := le_trans (by positivity) hb
  have t : W*(5*K)^2*|j*A| ≤ j*(M+N) := by
    rw [abs_mul,abs_of_nonneg pj]
    rcases h with h|h
    · simp [h]
    linarith only [mul_le_mul_of_nonneg_left h pj]
  apply le_of_mul_le_mul_left _ (show 0<(5*K)^2 by positivity)
  have z := (abs_add_le (j*A+B) C).trans (add_le_add_left (abs_add_le (j*A) B) _)
  have y : W*(5*K)^2*|j*A+B+C| ≤ (j+2*(5*K))*(M+N) := by
    linarith only [mul_le_mul_of_nonneg_left z (show 0≤W*(5*K)^2 by positivity),
      t,mul_le_mul_of_nonneg_left hb pk.le,mul_le_mul_of_nonneg_left hc pk.le]
  linarith only [mul_le_mul_of_nonneg_left y pk.le,mul_le_mul_of_nonneg_right u m]

end
end JFWing
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200

theorem jacobi_fisher_harmonic_product_bound {a b x q K : ℝ} {i : ℕ} (ha : 1/2≤a) (hb : 1≤b) (hx : 0<x) (hy : x<1)
    (pq : 0<q) (pk : 0<K) (size : 50*K^2≤(1-x)*q^2)
    (r : ℕ) (D E : JFWing.Data a b q i) (j l : ℕ) (jk : j≤K)
    (h : D.j+E.j=2*j+l) (t : D.r+E.r=2*r+l) (d : r≤D.r) (e : r≤E.r) :
    2*(2*K)^r*(5*K)^l*|(JFWing.takeR r (q+r) (JFWing.prod D E j)).eval x|≤D.vol x+E.vol x := by
  induction r generalizing D E j l with
  | zero =>
    simp only [JFWing.takeR,pow_zero,mul_one]
    exact JFWing.basebd D E ha hb hx hy pq (by linarith only [size]) j l h (by omega)
  | succ r ih =>
    have p := ih (D.next (by omega)) E j (l+1) jk
      (by simp only [JFWing.Data.next];omega) (by simp only [JFWing.Data.next];omega)
      (by simp only [JFWing.Data.next];omega) (by omega)
    have s := ih D (E.next (by omega)) j (l+1) jk
      (by simp only [JFWing.Data.next];omega) (by simp only [JFWing.Data.next];omega)
      (by omega) (by simp only [JFWing.Data.next];omega)
    rw [JFWing.takeR,JFWing.prodnext D E j (r+1) (by omega) (by omega) (by omega),
      Nat.cast_succ,show q+(↑r+1)-1=q+r by ring,JFWing.tadd,JFWing.tadd,JFWing.tmul,
      eval_add,eval_add,eval_mul,eval_C,pow_succ,show
        2*((2*K)^r*(2*K))*(5*K)^l=2*(2*K)^r*(5*K)^l*(2*K) by ring]
    apply JFWing.triangle _ _ _ _ _ _ _ _ (by positivity) pk (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_right jk pk.le]
    · by_cases hj : j=0
      · left; simp [hj]
      right
      have jk' : (↑(j-1:ℕ):ℝ)≤K := le_trans (by exact_mod_cast Nat.sub_le j 1) jk
      have v := ih D E (j-1) (l+2) jk' (by omega) (by omega) (by omega) (by omega)
      rwa [pow_add,←mul_assoc] at v
    · rw [pow_succ,←mul_assoc] at p
      exact p.trans (add_le_add (D.dec ha hb hx hy _) le_rfl)
    rw [pow_succ,←mul_assoc] at s
    exact s.trans (add_le_add le_rfl (E.dec ha hb hx hy _))

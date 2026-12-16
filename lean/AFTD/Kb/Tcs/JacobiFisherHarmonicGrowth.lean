import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_harmonic_growth

Topic: combinatorics   Node: 6865838b0a76

Provenance: helper lemma. OP-3727. Bound on the Jacobi iterates motivated by arXiv:2612.17520, Section 4. Complete a square using the two homogeneous derivatives. The nonnegative decomposition carries this inequality through every subsequent lowering.

For parameters at least 1/2, take a square generator X^i(1−X)^j f² of real degree parameter n=2m+i+j with f killed by Q at a+i,b+j,m. On the open unit interval, its (k+1)st harmonic lowering dominates (n−k)²/2 times its kth lowering.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1800000
variable {a b m x : ℝ} {i j : ℕ} {f : ℝ[X]}

lemma lift_rep (ha : 1/2≤a) (hb : 1/2≤b) (K : ℕ)
    (P : ℝ → ℝ[X] → Prop)
    (add : ∀ n f g, P n f → P n g → P n (f+g))
    (scale : ∀ n c f, 0≤c → P n f → P n (C c*f))
    (zero : ∀ n, P n 0)
    (n : ℝ)
    (base : ∀ (i j : ℕ) (m : ℝ) (f : ℝ[X]), j≤K → 2*m+i+j=n →
      Q (a+i) (b+j) m f=0 → P n (term i j f))
    (k i j : ℕ) (m : ℝ) (f : ℝ[X]) (e : Q (a+i) (b+j) m f=0)
    (jk : j+k≤K) (deg : 2*m+i+j=n+k) :
    P n (rep a b k (n+k) (term i j f)) := by
  induction k generalizing i j m f with
  | zero =>
    rw [Nat.cast_zero,add_zero] at deg
    exact base i j m f (by omega) deg e
  | succ k ih =>
    rw [rep,←deg,jacobi_fisher_harmonic_split _ _ ha hb _ _ _ _ e,
      show 2*m+↑i+↑j-1=n+k by push_cast at deg;linarith]
    simp only [repadd,repmul]
    obtain ⟨pa,ua⟩ := wle ha i
    obtain ⟨pb,ub⟩ := wle hb j
    refine add _ _ _ (add _ _ _ (add _ _ _ (scale _ _ _ (sub_nonneg.mpr ua) ?_) ?_)
      (scale _ _ _ (sub_nonneg.mpr ub) ?_)) ?_
    · apply ih _ _ (m-1) _ _ (by omega) (by push_cast at deg ⊢;linarith)
      rw [Nat.cast_succ,←add_assoc a,←ucomm,e]
      simp [U]
    · cases i with
      | zero => simpa [w] using zero n
      | succ i =>
        apply scale _ _ _ pa
        rw [Nat.add_sub_cancel, Nat.cast_succ,show a+(↑i+1)-1=a+i by ring]
        apply ih _ _ m _ _ (by omega) (by push_cast at deg;linarith)
        rw [Nat.cast_succ,←add_assoc a] at e
        rw [xcomm,e];simp [U]
    · apply ih _ _ (m-1) _ _ (by omega) (by push_cast at deg ⊢;linarith)
      rw [Nat.cast_succ,←add_assoc b,←commute,e]
      simp [R]
    cases j with
    | zero => simpa [w] using zero n
    | succ j =>
      apply scale _ _ _ pb
      rw [Nat.add_sub_cancel,Nat.cast_succ,show b+(↑j+1)-1=b+j by ring]
      apply ih _ _ m _ _ (by omega) (by push_cast at deg;linarith)
      rw [Nat.cast_succ,←add_assoc b] at e
      rw [ycomm,e];simp [R]

lemma growth (ha : 1/2≤a) (hb : 1/2≤b) (hx : 0<x) (hy : x<1)
    (e : Q (a+i) (b+j) m f=0) :
    (2*m+i+j)^2*(term i j f).eval x≤2*(Q a b (2*m+i+j) (term i j f)).eval x := by
  have s (u : ℝ) (h : 1/2≤u) (l : ℕ) : 0≤l*(2*u+l-2) := by
    cases l with
    | zero => simp
    | succ l =>
      push_cast
      exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) l])
  let y := 1-x
  have py : 0<y := sub_pos.mpr hy
  let z := f.eval x
  let t := (derivative f).eval x
  have z0 (x : ℝ) (l : ℕ) : x*(l:ℝ)*x^(l-1)=l*x^l := by
    cases l with
    | zero => simp
    | succ l => rw [Nat.add_sub_cancel,pow_succ];ring
  apply le_of_mul_le_mul_left _ (mul_pos hx py)
  unfold term
  rw [qpow,qsquare _ _ _ _ _ _ e]
  simp only [eval_mul,eval_pow,eval_add,eval_C,Y,U,R,eval_sub,eval_X,eval_one,eval_ofNat]
  have v := mul_nonneg (show 0≤x^i*y^j by positivity)
    (show 0≤(2*x*y*t+(i*y-j*x)*z)^2+
      ↑i*(2*a+i-2)*y*z^2+↑j*(2*b+j-2)*x*z^2 from
      add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (s a ha i) py.le) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (s b hb j) hx.le) (sq_nonneg _)))
  have v1 := congrArg (fun w => 2*w*(a+i-1)*y^(j+1)*z^2) (z0 x i)
  have v2 := congrArg (fun w => 2*w*(b+j-1)*x^(i+1)*z^2) (z0 y j)
  unfold y z t at *
  simp only [pow_succ _ j,pow_succ _ i] at v1 v2 ⊢
  linarith only [v,v1,v2]

end
end JFWing
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200

theorem jacobi_fisher_harmonic_growth {a b m x : ℝ} {i j : ℕ} {f : ℝ[X]} (ha : 1/2≤a) (hb : 1/2≤b) (hx : 0<x) (hy : x<1)
    (e : Q (a+i) (b+j) m f=0) (k : ℕ) :
    let n := 2*m+i+j
    (n-k)^2*(JFWing.rep a b k n (JFWing.term i j f)).eval x ≤
      2*(JFWing.rep a b (k+1) n (JFWing.term i j f)).eval x := by
  intro n
  rw [JFWing.repend]
  have h := JFWing.lift_rep ha hb (j+k)
    (fun z p => z^2*p.eval x ≤ 2*(Q a b z p).eval x)
    (by intro u p q hp hq
        rw [eval_add,show Q a b u (p+q)=Q a b u p+Q a b u q by simp [Q,L];ring,eval_add]
        linarith)
    (by intro u c p hc hp
        rw [show Q a b u (C c*p)=C c*Q a b u p by simp [Q,L,derivative_mul];ring,
          eval_mul,eval_C,eval_mul,eval_C]
        linarith only [mul_le_mul_of_nonneg_left hp hc])
    (by intros; simp [Q,L]) (n-k)
    (by intro i j m f _ he h; rw [←he];exact JFWing.growth ha hb hx hy h)
    k i j m f e le_rfl (by unfold n; ring)
  rwa [sub_add_cancel] at h

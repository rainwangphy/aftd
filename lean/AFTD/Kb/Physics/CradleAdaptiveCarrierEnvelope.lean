import AFTD.Prelude
import AFTD.Kb.Physics.CradleTentQuadrature
import AFTD.Kb.Physics.CradleTwoZeroWaveEnvelope
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_adaptive_carrier_envelope

Topic: classical_mechanics   Node: d3ed2c40d80a

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Give each angular quadrature sample its own local polynomial. Symmetrize the weights in angle, then take the even part in the signed argument. Multiply by the common polynomial with two prescribed zeros. Control distant samples using the second moment of the same quadrature.

Let f be even on the reals. At each point in [−L,L] suppose a real polynomial of degree at most 2h+1 is given. For M≥1, L,a positive and M²a≥2L², there is one polynomial P of degree at most h+3M vanishing at −a and −2a. For |x|≤L, evaluate the local polynomials at both signs of x using centers L cos(−2πk/(2M+1)), |k|≤M. If their absolute errors from f are bounded by B, and by ε for centers within Lδ of the evaluation point, then |P(x²)−f(x)|≤4(ε+24B/(Mδ)²)+6L²|f(x)|/(M²a) for every δ>0 and ε,B≥0.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200

namespace CradleAdaptive
open Real Polynomial
noncomputable section

lemma even_part {h : ℕ} {p : Polynomial ℝ} (dp : p.natDegree ≤ 2*h+1) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ h ∧ ∀ x, q.eval (x^2)=(p.eval x+p.eval (-x))/2 := by
  let s := range (2*h+2)
  let f := fun i : ℕ => if Even i then C (p.coeff i)*X^(i/2) else (0 : Polynomial ℝ)
  refine ⟨∑ i ∈ s, f i, natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · intro i hi
    have hs : i < 2*h+2 := mem_range.mp hi
    unfold f
    split
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)
    simp
  intro x
  have d : p.natDegree < 2*h+2 := by omega
  rw [eval_finsetSum, p.eval_eq_sum_range' d, p.eval_eq_sum_range' d, ← sum_add_distrib,
    Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h|h
  · simp only [f,if_pos h,eval_mul,eval_C,eval_pow,eval_X,Even.neg_pow h,← pow_mul]
    rw [Nat.mul_div_cancel' h.two_dvd]
    ring
  · simp only [f,if_neg (Nat.not_even_iff_odd.mpr h),eval_zero,Odd.neg_pow h];ring

def E (t : ℝ) := Complex.exp (↑t*Complex.I)

lemma cosine_bound {L x y δ : ℝ} (pl : 0 < L) (h : ‖E x-E y‖ ≤ δ) :
    |L*cos x-L*cos y| ≤ L*δ := by
  have a := (Complex.abs_re_le_norm (E x-E y)).trans h
  simp only [E,Complex.sub_re,Complex.exp_ofReal_mul_I_re] at a
  rw [← mul_sub,abs_mul,abs_of_pos pl]
  exact mul_le_mul_of_nonneg_left a pl.le

lemma mix {M h : ℕ} {L : ℝ} (pl : 0 < L)
    (p : ℤ → Polynomial ℝ)
    (dp : ∀ k ∈ Icc (-(M:ℤ)) (M:ℤ), (p k).natDegree ≤ 2*h+1)
    (w : ℝ → ℤ → ℝ)
    (hw : ∀ f : ℤ → ℝ, ∃ P Q : Polynomial ℝ, P.natDegree ≤ 2*M ∧ Q.natDegree < 2*M ∧
        ∀ x, (∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), f k*w x k) =
          P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x) :
    ∃ r : Polynomial ℝ, r.natDegree ≤ 2*(h+M)+1 ∧
      ∀ x, r.eval (L*cos x) =
        ((∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), (p k).eval (L*cos x)*w x k) +
         (∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), (p k).eval (L*cos (-x))*w (-x) k))/2 := by
  classical
  let J := Icc (-(M:ℤ)) (M:ℤ)
  have each (i : ℤ) : ∃ P : Polynomial ℝ, P.natDegree ≤ 2*M ∧
      ∀ x, i ∈ J → P.eval (cos x)=(w x i+w (-x) i)/2 := by
    obtain ⟨P,Q,hp,_,e⟩ := hw (fun k => if k=i then 1 else 0)
    refine ⟨P,hp,fun x hi => ?_⟩
    have a := e x
    have b := e (-x)
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',if_pos (show i ∈ Icc (-(M:ℤ)) (M:ℤ) from hi),
      cos_neg,sin_neg] at a b
    linarith
  choose P hp eq using each
  let Z : Polynomial ℝ := C L⁻¹ * X
  have dz : Z.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  refine ⟨∑ k ∈ J, p k*(P k).comp Z, natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · intro k hk
    have d : ((P k).comp Z).natDegree ≤ 2*M :=
      natDegree_comp_le.trans ((Nat.mul_le_mul (hp k) dz).trans (by simp))
    exact natDegree_mul_le.trans ((Nat.add_le_add (dp k hk) d).trans (by omega))
  intro x
  rw [eval_finsetSum, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have ez : Z.eval (L*cos x)=cos x := by
    simp [Z,pl.ne']
  rw [eval_mul,eval_comp,ez,eq i x hi,cos_neg]
  ring

lemma near {M : ℕ} (pm : 1 ≤ M) {L : ℝ} (pl : 0 < L) (y : ℤ → ℝ)
    (p : ℤ → Polynomial ℝ) (f : ℝ → ℝ)
    (w : ℝ → ℤ → ℝ)
    (pw : ∀ x k, 0 ≤ w x k)
    (sw : ∀ x, ∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), w x k = 1)
    (var : ∀ x, (M:ℝ)^2*(∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), w x k*‖E x-E (y k)‖^2) ≤ 24)
    (x : ℝ) {δ ε B : ℝ} (pd : 0 < δ) (pe : 0 ≤ ε) (pb : 0 ≤ B)
    (all : ∀ k ∈ Icc (-(M:ℤ)) (M:ℤ),
      |(p k).eval (L*cos x)-f (L*cos x)| ≤ B)
    (loc : ∀ k ∈ Icc (-(M:ℤ)) (M:ℤ), |L*cos x-L*cos (y k)| ≤ L*δ →
      |(p k).eval (L*cos x)-f (L*cos x)| ≤ ε) :
    |(∑ k ∈ Icc (-(M:ℤ)) (M:ℤ), (p k).eval (L*cos x)*w x k) - f (L*cos x)| ≤
      ε+24*B/((M:ℝ)*δ)^2 := by
  let J := Icc (-(M:ℤ)) (M:ℤ)
  let z := L*cos x
  have e : (∑ k ∈ J, (p k).eval z*w x k)-f z =
      ∑ k ∈ J, ((p k).eval z-f z)*w x k := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,J,sw,mul_one]
  change |(∑ k ∈ J, (p k).eval z*w x k)-f z| ≤ _
  rw [e]
  have one (k) (hk : k ∈ J) : |((p k).eval z-f z)*w x k| ≤
      ε*w x k+B/δ^2*(w x k*‖E x-E (y k)‖^2) := by
    rw [abs_mul,abs_of_nonneg (pw _ _)]
    by_cases h : ‖E x-E (y k)‖ ≤ δ
    · exact (mul_le_mul_of_nonneg_right (loc k hk (cosine_bound pl h)) (pw _ _)).trans
        (le_add_of_nonneg_right (by have := pw x k; positivity))
    have h' : 1 ≤ ‖E x-E (y k)‖^2/δ^2 := (one_le_div (by positivity)).mpr (by nlinarith)
    have hb := mul_le_mul_of_nonneg_right (all k hk) (pw x k)
    have hw := le_mul_of_one_le_right (mul_nonneg pb (pw x k)) h'
    unfold z
    rw [show B/δ^2*(w x k*‖E x-E (y k)‖^2) = B*w x k*(‖E x-E (y k)‖^2/δ^2) by ring]
    exact (hb.trans hw).trans (le_add_of_nonneg_left (mul_nonneg pe (pw x k)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sw,mul_one]
  apply add_le_add_right
  have v := mul_le_mul_of_nonneg_left (var x) pb
  have mp : 0 < (M:ℝ) := by positivity
  field_simp
  linarith only [v]

end
end CradleAdaptive
open CradleAdaptive

theorem cradle_adaptive_carrier_envelope {M h : ℕ} (pm : 1 ≤ M)
    {L a : ℝ} (pl : 0 < L) (pa : 0 < a) (hm : 1 ≤ (M:ℝ)^2*(a/(2*L^2)))
    (f : ℝ → ℝ) (ef : ∀ y, f (-y)=f y)
    (p : ℝ → Polynomial ℝ) (dp : ∀ y, |y| ≤ L → (p y).natDegree ≤ 2*h+1) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ h+3*M ∧ P.eval (-a)=0 ∧ P.eval (-(2*a))=0 ∧
      ∀ x : ℝ, |x| ≤ L →
      ∀ δ ε B : ℝ, 0 < δ → 0 ≤ ε → 0 ≤ B →
      (∀ z : ℝ, |z|=|x| → ∀ k ∈ Finset.Icc (-(M:ℤ)) (M:ℤ),
        let y := L*Real.cos (-(2*Real.pi*((k:ℝ)/(2*M+1))))
        |(p y).eval z-f z| ≤ B ∧ (|z-y| ≤ L*δ → |(p y).eval z-f z| ≤ ε)) →
      |P.eval (x^2)-f x| ≤ 4*(ε+24*B/((M:ℝ)*δ)^2)+3/((M:ℝ)^2*(a/(2*L^2)))*|f x| := by
  let q := a/(2*L^2)
  let J := Icc (-(M:ℤ)) (M:ℤ)
  let y (k : ℤ) := -(2*Real.pi*((k:ℝ)/(2*M+1)))
  let r (k : ℤ) := p (L*Real.cos (y k))
  have dr (k) (_ : k ∈ J) : (r k).natDegree ≤ 2*h+1 := by
    apply dp
    rw [abs_mul,abs_of_pos pl]
    exact mul_le_of_le_one_right pl.le (Real.abs_cos_le_one _)
  obtain ⟨w,pw,sw,v,poly⟩ := cradle_tent_quadrature M pm
  obtain ⟨R,hr,er⟩ := CradleAdaptive.mix pl r dr w poly
  obtain ⟨A,ha,e⟩ := CradleAdaptive.even_part hr
  obtain ⟨H,hd,h1,h2,hg⟩ := CradleLocalize.lock M q (by unfold q;positivity) hm
  let Z : Polynomial ℝ := 1-Polynomial.C ((2*L^2)⁻¹)*Polynomial.X
  have dz : Z.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le
    (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have dh : (H.comp Z).natDegree ≤ 2*M :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hd dz).trans (by simp))
  have de (x : ℝ) : Z.eval x = 1-x/(2*L^2) := by simp [Z,div_eq_mul_inv,mul_comm]
  refine ⟨H.comp Z * A,Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add dh ha).trans (by omega)),?_,?_,?_⟩
  · rw [Polynomial.eval_mul,Polynomial.eval_comp,de,show 1- -a/(2*L^2)=1+q by unfold q;ring,h1,zero_mul]
  · rw [Polynomial.eval_mul,Polynomial.eval_comp,de,show 1- -(2*a)/(2*L^2)=1+2*q by unfold q;ring,h2,zero_mul]
  intro x hx δ ε B pd pe pb hyp
  let D := ε+24*B/((M:ℝ)*δ)^2
  have close (t : ℝ) (ht : |L*Real.cos t| = |x|) :
      |(∑ k ∈ J, (r k).eval (L*Real.cos t)*w t k)-f (L*Real.cos t)| ≤ D :=
    CradleAdaptive.near pm pl y r f w pw sw v t pd pe pb
      (fun k hk => (hyp _ ht k hk).1) (fun k hk => (hyp _ ht k hk).2)
  have point (z : ℝ) (hz : |z|=|x|) : |R.eval z-f z| ≤ D := by
    let t := Real.arccos (z/L)
    have hl : |z/L| ≤ 1 := by
      rw [abs_div,abs_of_pos pl,div_le_iff₀ pl]; linarith
    have et : L*Real.cos t=z := by
      rw [show Real.cos t=z/L from Real.cos_arccos (abs_le.mp hl).1 (abs_le.mp hl).2,
        mul_div_cancel₀ _ pl.ne']
    have et' : L*Real.cos (-t)=z := by rw [Real.cos_neg,et]
    have u := close t (by rw [et,hz])
    have u' := close (-t) (by rw [et',hz])
    have rr := er t
    rw [et,et'] at rr
    rw [et] at u
    rw [et'] at u'
    rw [rr]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp u,abs_le.mp u'])
  have ap : |A.eval (x^2)-f x| ≤ D := by
    have u := point x rfl
    have b := point (-x) (abs_neg x)
    rw [ef] at b
    rw [e]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp u,abs_le.mp b])
  have hz : |Z.eval (x^2)| ≤ 1 := by
    rw [de,abs_le]
    have he : x^2/(2*L^2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [sq_abs x,abs_nonneg x])
    constructor <;> linarith [show 0 ≤ x^2/(2*L^2) by positivity]
  have lock := hg (Real.arccos (Z.eval (x^2)))
  rw [Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2] at lock
  have hb : |H.eval (Z.eval (x^2))| ≤ 4 := by
    have he : 3/((M:ℝ)^2*q) ≤ 3 :=
      (div_le_iff₀ (by linarith : 0 < (M:ℝ)^2*q)).mpr (by linarith)
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp lock])
  rw [Polynomial.eval_mul,Polynomial.eval_comp]
  let t := H.eval (Z.eval (x^2))
  rw [show t*A.eval (x^2)-f x=t*(A.eval (x^2)-f x)+(t-1)*f x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (t-1)]
  exact add_le_add (mul_le_mul hb ap (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right lock (abs_nonneg _))

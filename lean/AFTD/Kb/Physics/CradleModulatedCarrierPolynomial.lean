import AFTD.Prelude
import AFTD.Kb.Physics.CradleTwoZeroWaveEnvelope
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_modulated_carrier_polynomial

Topic: classical_mechanics   Node: 45221ef075dd

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Set y=2L sin(θ/2). Approximate f(y) and g(y) cos(θ/2) separately and project onto even and odd parts. Compose with cos θ=1−y²/(2L²). The second term uses y² S(y²) Q(cos θ)/L. This gives a degree-limited product of an old displacement and flux with localized envelopes, exactly preserving both required negative evaluations.

Given M≥1, L,a>0 with M²a≥2L² and real polynomials R,S of degrees at most h, fix even f and odd g bounded by one in absolute value. There is a real polynomial p of degree at most h+4M with zeros at −a and −2a. For every |y|≤L, δ>0 and ε≥0, if |f(y)−f(z)|+|g(y)−g(z)|≤ε for |y−z|≤2Lδ, then |p(y²)−R(y²)f(y)−y S(y²)g(y)| is at most (|R(y²)|+2|y S(y²)|)(ε+δ+48/(Mδ)²+6L²/(M²a)).
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleMod
open Finset Real Polynomial
noncomputable section

def E (x : ℝ) := Complex.exp (↑x*Complex.I)
def F (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (2*L*Real.sin (x/2))
def G (L : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (2*L*Real.sin (x/2))*Real.cos (x/2)

lemma close {x y δ : ℝ} (h : ‖E x-E y‖ ≤ δ) :
    ∃ z : ℂ, (z = E (y/2) ∨ z = -E (y/2)) ∧ ‖E (x/2)-z‖ ≤ δ := by
  have e (a : ℝ) : E (a/2)^2=E a := by
    rw [E,E,pow_two,← Complex.exp_add]
    congr 1
    push_cast
    ring
  let a := E (x/2)
  let b := E (y/2)
  have hh : ‖a-b‖*‖a+b‖ ≤ δ := by
    rw [← norm_mul,mul_comm,← sq_sub_sq]
    unfold a b
    rwa [e,e]
  have ha : ‖a‖=1 := Complex.norm_exp_ofReal_mul_I _
  have he : 2 ≤ ‖a-b‖+‖a+b‖ := by
    have h0 := norm_add_le (a-b) (a+b)
    rw [show a-b+(a+b)=2*a by ring,norm_mul,Complex.norm_ofNat,ha] at h0
    linarith
  by_cases h' : 1 ≤ ‖a+b‖
  · exact ⟨b,Or.inl rfl,(le_mul_of_one_le_right (norm_nonneg _) h').trans hh⟩
  refine ⟨-b,Or.inr rfl,?_⟩
  rw [sub_neg_eq_add]
  exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ ‖a-b‖)).trans hh

lemma local_pair {L x y δ ε : ℝ} {f g : ℝ → ℝ} (pl : 0 < L)
    (hg : ∀ y, |g y| ≤ 1) (ef : ∀ y, f (-y)=f y) (og : ∀ y, g (-y)= -g y)
    (hx : ∀ z : ℝ, |2*L*Real.sin (x/2)-z| ≤ 2*L*δ →
      |f (2*L*Real.sin (x/2))-f z|+|g (2*L*Real.sin (x/2))-g z| ≤ ε)
    (he : ‖E x-E y‖ ≤ δ) :
    |F L f x-F L f y| ≤ ε ∧ |G L g x-G L g y| ≤ ε+δ := by
  obtain ⟨z,hz,hd⟩ := close he
  have r : |Real.cos (x/2)-z.re| ≤ δ := by
    simpa only [E,Complex.sub_re,Complex.exp_ofReal_mul_I_re] using
      (Complex.abs_re_le_norm (E (x/2)-z)).trans hd
  have i : |Real.sin (x/2)-z.im| ≤ δ := by
    simpa only [E,Complex.sub_im,Complex.exp_ofReal_mul_I_im] using
      (Complex.abs_im_le_norm (E (x/2)-z)).trans hd
  have hf : F L f y=f (2*L*z.im) ∧ G L g y=g (2*L*z.im)*z.re := by
    rcases hz with rfl|rfl <;> simp only [F,G,E,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,Complex.neg_im,Complex.neg_re,mul_neg,ef,og,neg_mul,neg_neg,and_self]
  rw [hf.1,hf.2,F,G]
  specialize hx (2*L*z.im) (by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*L)]
    exact mul_le_mul_of_nonneg_left i (by positivity))
  refine ⟨by linarith [abs_nonneg (g (2*L*Real.sin (x/2))-g (2*L*z.im))],?_⟩
  let u := g (2*L*Real.sin (x/2))
  let v := g (2*L*z.im)
  have h1 : |u-v| ≤ ε := by unfold u v; linarith [abs_nonneg (f (2*L*Real.sin (x/2))-f (2*L*z.im))]
  refine (abs_sub_le _ (v*Real.cos (x/2)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans r

lemma local_neg {L x δ ε : ℝ} {f g : ℝ → ℝ} (ef : ∀ y, f (-y)=f y)
    (og : ∀ y, g (-y)= -g y)
    (hx : ∀ z : ℝ, |2*L*Real.sin (x/2)-z| ≤ 2*L*δ →
      |f (2*L*Real.sin (x/2))-f z|+|g (2*L*Real.sin (x/2))-g z| ≤ ε) :
    ∀ z : ℝ, |2*L*Real.sin (-x/2)-z| ≤ 2*L*δ →
      |f (2*L*Real.sin (-x/2))-f z|+|g (2*L*Real.sin (-x/2))-g z| ≤ ε := by
  intro z hz
  simp only [neg_div,Real.sin_neg,mul_neg,ef,og] at hz ⊢
  have h := hx (-z) (by rw [← abs_neg (_ - -z),neg_sub]; rwa [show -z-2*L*Real.sin (x/2) =
        -(2*L*Real.sin (x/2))-z by ring])
  rw [ef,og] at h
  rwa [show -g (2*L*Real.sin (x/2))-g z = -(g (2*L*Real.sin (x/2))- -g z) by ring,abs_neg]

end
end CradleMod

namespace CradleMod
open Real Polynomial

lemma pair {L q : ℝ} {M : ℕ} (pm : 1 ≤ M) (pl : 0 < L)
    (pq : 0 < q) (hm : 1 ≤ (M:ℝ)^2*q)
    {f g : ℝ → ℝ} (hf : ∀ y, |f y| ≤ 1) (hg : ∀ y, |g y| ≤ 1)
    (ef : ∀ y, f (-y)=f y) (og : ∀ y, g (-y)= -g y) :
    ∃ P Q : Polynomial ℝ, P.natDegree ≤ 4*M ∧ Q.natDegree < 4*M ∧
      P.eval (1+q)=0 ∧ P.eval (1+2*q)=0 ∧ Q.eval (1+q)=0 ∧ Q.eval (1+2*q)=0 ∧
      ∀ y : ℝ, |y| ≤ L →
      ∀ δ ε : ℝ, 0 < δ → 0 ≤ ε →
      (∀ z : ℝ, |y-z| ≤ 2*L*δ → |f y-f z| + |g y-g z| ≤ ε) →
        let X₀ := 1-y^2/(2*L^2)
        let D := ε+δ+48/((M:ℝ)*δ)^2 + 3/((M:ℝ)^2*q)
        |P.eval X₀-f y| ≤ D ∧ |Q.eval X₀*(y/L)-g y| ≤ 2*D := by
  obtain ⟨P,P',dp,_,p₁,p₂,_,_,ap⟩ := cradle_two_zero_wave_envelope M pm q pq hm (F L f)
    (fun x => hf _)
  obtain ⟨Q',Q,_,dq,_,_,q₁,q₂,aq⟩ := cradle_two_zero_wave_envelope M pm q pq hm (G L g)
    (fun x => by rw [G,abs_mul]; exact mul_le_one₀ (hg _) (abs_nonneg _) (Real.abs_cos_le_one _))
  refine ⟨P,Q,dp,dq,p₁,p₂,q₁,q₂,?_⟩
  intro y hy δ ε pd pe he X₀ D
  have approx (x : ℝ)
      (hx : ∀ z : ℝ, |2*L*Real.sin (x/2)-z| ≤ 2*L*δ →
      |f (2*L*Real.sin (x/2))-f z|+|g (2*L*Real.sin (x/2))-g z| ≤ ε) :
      |P.eval (Real.cos x)+P'.eval (Real.cos x)*Real.sin x-F L f x| ≤ D ∧
      |Q'.eval (Real.cos x)+Q.eval (Real.cos x)*Real.sin x-G L g x| ≤ D := by
    refine ⟨le_trans ((ap x).2 δ ε pd pe (fun z hz =>
      (local_pair pl hg ef og hx hz).1)) (by unfold D; linarith),?_⟩
    exact (aq x).2 δ (ε+δ) pd (by positivity) (fun z hz => (local_pair pl hg ef og hx hz).2)
  let u := Real.arcsin (y/(2*L))
  let x := 2*u
  have small : |y/(2*L)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)];linarith
  have hu : Real.sin u = y/(2*L) := Real.sin_arcsin
    (by linarith [abs_le.mp small]) (by linarith [abs_le.mp small])
  have hc : 1/2 ≤ Real.cos u := by
    have h := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs] at h
    rw [show Real.cos u = _ from Real.cos_arcsin (y/(2*L))]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have heq : x/2 = u := by unfold x;ring
  have ey : 2*L*Real.sin (x/2)=y := by rw [heq,hu,mul_div_cancel₀ _ (by positivity)]
  have hx : Real.cos x=X₀ := by
    have hh := Real.sin_sq_add_cos_sq u
    rw [hu] at hh
    rw [show x = 2*u from rfl,Real.cos_two_mul',hu]
    unfold X₀
    rw [show Real.cos u^2 = 1-(y/(2*L))^2 by linarith]
    field_simp
    ring
  have hsin : Real.sin x = y/L*Real.cos u := by
    rw [show x=2*u from rfl,Real.sin_two_mul,hu]; field_simp
  have hx' : ∀ z : ℝ, |2*L*Real.sin (x/2)-z| ≤ 2*L*δ →
      |f (2*L*Real.sin (x/2))-f z|+|g (2*L*Real.sin (x/2))-g z| ≤ ε := by rwa [ey]
  obtain ⟨a,b⟩ := approx x hx'
  obtain ⟨a',b'⟩ := approx (-x) (local_neg ef og hx')
  rw [heq] at ey
  simp only [F,G,neg_div,Real.sin_neg,Real.cos_neg,mul_neg,ey,ef,og,hx,hsin,heq] at a b a' b'
  constructor
  · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp a,abs_le.mp a'])
  have hmul : |(Q.eval X₀*(y/L)-g y)*Real.cos u| ≤ D :=
    abs_le.mpr (by constructor <;> linarith [abs_le.mp b,abs_le.mp b'])
  rw [abs_mul,abs_of_pos (by linarith : 0 < Real.cos u)] at hmul
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (Q.eval X₀*(y/L)-g y))]

end CradleMod

theorem cradle_modulated_carrier_polynomial (M h : ℕ) (pm : 1 ≤ M)
    (L a : ℝ) (pl : 0 < L) (pa : 0 < a)
    (hm : 1 ≤ (M:ℝ)^2*(a/(2*L^2)))
    (R S : Polynomial ℝ) (hr : R.natDegree ≤ h) (hs : S.natDegree ≤ h)
    (f g : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (hg : ∀ y, |g y| ≤ 1)
    (ef : ∀ y, f (-y) = f y) (og : ∀ y, g (-y) = -g y) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ h+4*M ∧ p.eval (-a)=0 ∧ p.eval (-(2*a))=0 ∧
      ∀ y : ℝ, |y| ≤ L →
      ∀ δ ε : ℝ, 0 < δ → 0 ≤ ε →
      (∀ z : ℝ, |y-z| ≤ 2*L*δ → |f y-f z| + |g y-g z| ≤ ε) →
        |p.eval (y^2) - (R.eval (y^2)*f y + y*S.eval (y^2)*g y)| ≤
          (|R.eval (y^2)| + 2*|y*S.eval (y^2)|) *
          (ε+δ+48/((M:ℝ)*δ)^2 + 3/((M:ℝ)^2*(a/(2*L^2)))) := by
  let q := a/(2*L^2)
  obtain ⟨P,Q,dp,dq,p₁,p₂,q₁,q₂,h⟩ := CradleMod.pair pm pl
    (by unfold q; positivity : 0 < q) hm hf hg ef og
  let Z : Polynomial ℝ := 1-Polynomial.C ((2*L^2)⁻¹)*Polynomial.X
  have dz : Z.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  let p := R*(P.comp Z)+Polynomial.C L⁻¹*Polynomial.X*S*(Q.comp Z)
  have dc (T : Polynomial ℝ) : (T.comp Z).natDegree ≤ T.natDegree :=
    Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left T.natDegree dz)
  have de (x : ℝ) : Z.eval x = 1-x/(2*L^2) := by simp [Z,div_eq_mul_inv,mul_comm]
  have ev (x : ℝ) : p.eval x = R.eval x*P.eval (1-x/(2*L^2)) +
      L⁻¹*x*S.eval x*Q.eval (1-x/(2*L^2)) := by
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
      Polynomial.eval_C,Polynomial.eval_X,de]
  refine ⟨p,?_,?_,?_,?_⟩
  · have d1 : (Polynomial.C L⁻¹*Polynomial.X*S).natDegree ≤ 1+S.natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) le_rfl)
    unfold p
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hr ((dc P).trans dp)))
      (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add d1 (dc Q)).trans
        (by clear * - hs dq; omega)))
  · rw [ev,show 1- -a/(2*L^2) = 1+q by unfold q;ring,p₁,q₁];ring
  · rw [ev,show 1- -(2*a)/(2*L^2) = 1+2*q by unfold q;ring,p₂,q₂];ring
  intro y hy δ ε pd pe he
  obtain ⟨a₁,a₂⟩ := h y hy δ ε pd pe he
  let x := 1-y^2/(2*L^2)
  have eq : p.eval (y^2) - (R.eval (y^2)*f y + y*S.eval (y^2)*g y) =
      R.eval (y^2)*(P.eval x-f y) + (y*S.eval (y^2))*(Q.eval x*(y/L)-g y) := by
    rw [ev]; unfold x; ring
  rw [eq]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul (y*S.eval _)]
  have hb := mul_le_mul_of_nonneg_left a₂ (abs_nonneg (y*S.eval (y^2)))
  exact (add_le_add (mul_le_mul_of_nonneg_left a₁ (abs_nonneg _)) hb).trans
    (le_of_eq (by unfold q; ring))

import AFTD.Prelude
import AFTD.Kb.Physics.CradleTwoGridNegativeEvaluationStability
import AFTD.Kb.Physics.SpringChainStiffnessFromMassComparison
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_one_scale_component_bound

Topic: classical_mechanics   Node: 28da4a0587ee

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Apply the two-grid negative evaluation estimate at each positive index through half degree. Use constant polynomials for the first mass and symmetry for the far half. Transfer the resulting mass bound to stiffness using the endpoint product scale.

Given two free spectral systems V,W on x,y starting at zero with symmetric components, y≥0, and interpolating row polynomials p,q with their degree bounds, compare the forms with weights V.p and c W.p at the endpoint product scale c>0. Assume relative squared norm change ≤e through half degree, 0≤e≤δ≤1/200. For each positive site j≤n/2 take t>0 common to all sites, pⱼ(−t²) nonzero and a lower-degree polynomial D reproducing old evaluation at −t² divided by pⱼ(−t²). Suppose t² times the old squared norm of D is at most kⱼ₋₁, e⁴ kⱼ₋₁≤δ²t²mⱼ, and the absolute log ratio of pⱼ to qⱼ at −t² and absolute new pairing of pⱼ,D are each ≤δ. Then m and M/c compare within 1+80δ, and k and K/c within (1+80δ)(1+2e).
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 2800000
namespace CradleOne
open CradleCuts hiding P
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ} {p : Fin (n+1) → ℝ[X]} {c : ℝ}

lemma data (V : Spectral x m k) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (_pc : 0 < c) (i : Fin (n+1)) :
    ort x (fun j => c*V.p j) (p i) i.val ∧ E (fun j => c*V.p j) (ev x (p i))=c/m i := by
  constructor
  · intro f df
    simp only [proj,vp,mul_assoc,←mul_sum]
    have e := zero_poly V i f df
    simp only [mul_assoc] at e
    rw [e,mul_zero]
  have z := V.orth i i
  rw [if_pos rfl] at z
  simp only [E,ev,vp,pow_two,mul_assoc,←mul_sum]
  simp only [mul_assoc] at z
  rw [z,mul_one_div]

lemma near {s t e : ℝ} (pe : 0 ≤ e) (se : e ≤ 1/200) (ps : 0 ≤ s)
    (h : |t-s| ≤ e*s) : s ≤ (1+2*e)*t ∧ t ≤ (1+2*e)*s := by
  rw [abs_le] at h
  constructor <;> linarith only [h.1,h.2,mul_nonneg pe ps,
    mul_le_mul_of_nonneg_left h.1 pe,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right se pe) ps]

end CradleOne

theorem spring_chain_one_scale_component_bound {n : ℕ}
    {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {p q : Fin (n+1) → Polynomial ℝ} {D : Fin n → Polynomial ℝ} {c e δ t : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0) (py : ∀ i, 0 ≤ y i)
    (mm : ∀ i, m i.rev=m i) (MM : ∀ i, M i.rev=M i)
    (kk : ∀ i, k i.rev=k i) (KK : ∀ i, K i.rev=K i)
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (dq : ∀ i, (q i).natDegree ≤ i.val) (vq : ∀ i j, (q i).eval (y j)=W.v i j)
    (pt : 0 < t) (pc : 0 < c) (pe : 0 ≤ e) (ed : e ≤ δ) (sd : δ ≤ 1/200)
    (scale : c*(W.p 0*CradleWave.P y)=V.p 0*CradleWave.P x)
    (change : ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      |c*CradleScale.E W.p (CradleScale.ev y f)-CradleScale.E V.p (CradleScale.ev x f)| ≤ e*CradleScale.E V.p (CradleScale.ev x f))
    (input : ∀ i : Fin n, 2*i.succ.val ≤ n →
      (p i.succ).eval (-(t^2)) ≠ 0 ∧ (D i).natDegree < i.succ.val ∧
      (∀ f : Polynomial ℝ, f.natDegree < i.succ.val →
        CradleScale.proj x V.p f (D i) = f.eval (-(t^2))/(p i.succ).eval (-(t^2))) ∧
      t^2*CradleScale.E V.p (CradleScale.ev x (D i)) ≤ k i ∧ e^4*k i ≤ δ^2*t^2*m i.succ ∧
      |Real.log ((p i.succ).eval (-(t^2))/(q i.succ).eval (-(t^2)))| ≤ δ ∧
      |CradleScale.proj y (fun j => c*W.p j) (p i.succ) (D i)| ≤ δ) :
    (∀ i, m i ≤ (1+80*δ)*(M i/c) ∧ M i/c ≤ (1+80*δ)*m i) ∧
    ∀ i, k i ≤ (1+80*δ)*(1+2*e)*(K i/c) ∧ K i/c ≤ (1+80*δ)*(1+2*e)*k i := by
  have pd := pe.trans ed
  have up (g : ℝ[X]) (dg : 2*g.natDegree ≤ n) :=
    CradleOne.near pe (ed.trans sd) (ep (fun j => (V.pp j).le) _) (change g dg)
  have pw (j) := (V.pp j).le
  have pz (j) := (mul_pos pc (W.pp j)).le
  have ch (f : ℝ[X]) (df : 2*f.natDegree ≤ n) :
      |E (fun j => c*W.p j) (ev y f)-E V.p (ev x f)| ≤ e*E V.p (ev x f) := by
    simpa only [E,mul_assoc,mul_sum] using change f df
  have row (a : Fin (n+1)) (ha : 2*a.val ≤ n) :
      1/m a ≤ (1+80*δ)*(c/M a) ∧ c/M a ≤ (1+80*δ)*(1/m a) := by
    cases a using Fin.cases with
    | zero =>
      have h := up 1 (by simp)
      have w := V.orth 0 0
      have z := W.orth 0 0
      simp only [V.init,W.init,if_true,mul_one] at w z
      simp only [E,ev,eval_one,one_pow,mul_one,w,z,mul_one_div c] at h
      have larger : 1+2*e ≤ 1+80*δ := by linarith
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right larger (div_pos pc (W.hm _)).le),
        h.2.trans (mul_le_mul_of_nonneg_right larger (one_div_pos.mpr (V.hm _)).le)⟩
    | succ i =>
      obtain ⟨np,dd,rep,small,ctrl,lg,test⟩ := input i ha
      have va := CradleOne.data V vp one_pos i.succ
      simp only [one_mul] at va
      obtain ⟨op,en⟩ := va
      obtain ⟨oq,eq⟩ := CradleOne.data W vq pc i.succ
      have pp := en.symm ▸ (one_div_pos.mpr (V.hm i.succ))
      have pq := eq.symm ▸ div_pos pc (W.hm i.succ)
      have nq := nonroot (dq _) oq py pz pq (pow_pos pt 2)
      have norm : e^4*E V.p (ev x (p i.succ))*E V.p (ev x (D i)) ≤ δ^2 := by
        rw [en,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (V.hm _)]
        apply le_of_mul_le_mul_left _ (pow_pos pt 2)
        linarith only [ctrl,mul_le_mul_of_nonneg_left small (pow_nonneg pe 4)]
      rw [←en,←eq]
      exact cradle_two_grid_negative_evaluation_stability pw pz (dp _) (dq _) dd op oq pp pq pe ed sd
        (fun f df => ch f (by omega)) np nq lg rep norm test
  have mass (i) : m i ≤ (1+80*δ)*(M i/c) ∧ M i/c ≤ (1+80*δ)*m i := by
    have r : 1/m i ≤ (1+80*δ)*(c/M i) ∧ c/M i ≤ (1+80*δ)*(1/m i) := by
      by_cases t : 2*i.val ≤ n
      · exact row i t
      simpa only [mm i,MM i] using row i.rev (by rw [Fin.val_rev];omega)
    have pm := V.hm i
    have pM := W.hm i
    constructor
    · have u := r.2
      field_simp at u ⊢
      linarith only [u]
    have u := r.1
    field_simp at u ⊢
    linarith only [u]
  exact ⟨mass,spring_chain_stiffness_from_mass_comparison V W x0 y0 mm MM kk KK
    (by positivity) (by positivity) pc scale up mass⟩

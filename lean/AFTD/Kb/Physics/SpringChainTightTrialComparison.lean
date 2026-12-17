import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.SpringChainTightCarrierRows
import AFTD.Kb.Physics.SpringChainTightPhaseQuantization
import AFTD.Kb.Physics.SpringChainDeepBandLogBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tight_trial_comparison

Topic: classical_mechanics   Node: af115af89da8

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

Let V,W be spectral systems on nonnegative x,y with degree i rows p,q. Suppose the inverse-weighted energies at every negative test point compare within R≥1 after scaling W by c>0. At t>0 assume the reference energy with weights tDV.p/(x+t²) is ≥10⁻⁶⁰ for D>0. For A≥10⁷³R² the absolute log change of p/q from −t² to −2t² is ≤A. Every polynomial of degree ≤i agreeing with p at −t² has energy at least 1/A under weights (tDc/(10¹³R))W.p/(y+t²).
-/

section
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3400
namespace CradleTightDeriv
open CradleSegment
variable {n : ℕ} {u : Fin (n+1) → ℝ} {B : ℝ} {b d : ℕ → ℝ}

lemma calcrows (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n) (p : Polynomial ℝ) (dp : p.natDegree ≤ i.val) :
    let X := fun j => u j/((n:ℝ)/100)
    let w := fun j => d 0^2*V.p j
    (∀ j, p.eval (X j^2)=V.v i j) →
    (∑ j, w j)=1 ∧
    (∀ y : ℝ, |y| ≤ 1/10^19 → |p.eval (y^2)| ≤ 10^12) ∧
    (∑ j, w j*((p.eval (X j^2))^2)) ≤ 10^121 := by
  intro X w vp
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx := CradleLowPick.square u0 mono
  have xm : StrictMono X := fun _ _ h => div_lt_div_of_pos_right (mono h) (by positivity)
  have x0 : X 0=0 := by simp [X,u0]
  obtain ⟨sw,q,_,_,dq,vq,row⟩ := spring_chain_tight_carrier_rows (by omega) pb sb c g f hx.injective u0 V
  have eq : p=q i := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ (CradleLowPick.square x0 xm).injective.injOn
      _ _ (fun j _ => (vp j).trans (vq i j).symm)
    · rw [card_univ,Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast dp.trans_lt i.isLt)
    rw [card_univ,Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (dq i).trans_lt i.isLt)
  let k : Fin n := ⟨i.val,by omega⟩
  have e : k.castSucc=i := rfl
  rw [eq,←e]
  exact ⟨sw,fun y hy => ((row k).2.2.2.1 y hy).2.2.2.trans (by norm_num),
    (row k).2.2.2.2.2.trans (by norm_num)⟩

lemma quant (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) :
    let X := fun j => u j/((n:ℝ)/100)
    let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
    let T := fun x => ∑ j ∈ range n, 2*Real.arcsin (a j*x)
    ∀ j, X j ≤ 1/10^50 →
      |T (X j)-Real.pi*j.val| ≤ 10^18*(1/(n:ℝ)+X j) := by
  intro X a T j h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < (n:ℝ)/100 := by positivity
  have low : u j ≤ (n:ℝ)/10^21 := by
    linarith only [(div_le_iff₀ lp).mp h,np]
  have val := spring_chain_tight_phase_quantization (by omega) pb sb c g f mono u0 V j low
  have eq : T (X j)=∑ l ∈ range n, 2*Real.arcsin (u j/(2*b (2*l+1))) := by
    apply sum_congr rfl
    intro l hl
    have b0 := c.p (2*l+1) (by omega) (by have := mem_range.mp hl;omega)
    have eq' : a l*X j=u j/(2*b (2*l+1)) := by unfold a X;field_simp
    rw [eq']
  have pu : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  rw [eq]
  apply val.trans
  have z : u j/(n:ℝ) ≤ X j := div_le_div_of_nonneg_left pu lp (by linarith)
  linarith
end CradleTightDeriv

theorem spring_chain_tight_trial_data {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n) (p : Polynomial ℝ) (dp : p.natDegree ≤ i.val) :
    let X := fun j => u j/((n:ℝ)/100)
    let w := fun j => d 0^2*V.p j
    let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
    let T := fun x => ∑ j ∈ range n, 2*Real.arcsin (a j*x)
    (∀ j, p.eval (X j^2)=V.v i j) →
    (∑ j, w j)=1 ∧
    (∀ y : ℝ, |y| ≤ 1/10^19 → |p.eval (y^2)| ≤ 10^12) ∧
    (∑ j, w j*((p.eval (X j^2))^2)) ≤ 10^121 ∧
    ∀ j, X j ≤ 1/10^50 →
      |T (X j)-Real.pi*j.val| ≤ 10^18*(1/(n:ℝ)+X j) := by
  intro X w a T vp
  obtain ⟨h,l,e⟩ := CradleTightDeriv.calcrows pn pb sb c g f mono u0 V i si p dp vp
  exact ⟨h,l,e,CradleTightDeriv.quant pn pb sb c g f mono u0 V⟩
end

open Finset CradleSegment
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

theorem spring_chain_tight_trial_comparison {n : ℕ}
    {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (px : ∀ j, 0 ≤ x j) (py : ∀ j, 0 ≤ y j)
    (i : Fin (n+1)) {p q : Polynomial ℝ}
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    {c R A D t : ℝ} (pc : 0<c) (pr : 1 ≤ R) (pd : 0 < D)
    (big : 10^73*R^2 ≤ A) (pt : 0<t)
    (cmp : ∀ a : ℝ, 0<a → ∀ f : Polynomial ℝ, f.natDegree ≤ i.val →
      let U := ∑ j, V.p j/(x j+a)*f.eval (x j)^2
      let Z := c*(∑ j, W.p j/(y j+a)*f.eval (y j)^2)
      Z ≤ R*U ∧ U ≤ R*Z)
    (en : 1/10^60 ≤ ∑ j, t*(D*V.p j)/(x j+t^2)*V.v i j^2) :
    let z := D*c/(10^13*R)
    (∀ f : Polynomial ℝ, f.natDegree ≤ i.val → f.eval (-(t^2))=p.eval (-(t^2)) →
      1/A ≤ (∑ j, (t*z)*W.p j/(y j+t^2)*f.eval (y j)^2)) ∧
    |Real.log (p.eval (-(2*t^2))/q.eval (-(2*t^2))) -
       Real.log (p.eval (-(t^2))/q.eval (-(t^2)))| ≤ A := by
  intro z
  have rp : 0 < R := by linarith
  have ap : 0 < A := lt_of_lt_of_le (by positivity) big
  have bound (a : ℝ) (pa : 0<a) (f : Polynomial ℝ) (df : f.natDegree ≤ i.val) :
      c * CradleWalk.norm y W.p a f ≤ R * CradleWalk.norm x V.p a f ∧
      CradleWalk.norm x V.p a f ≤ R * (c * CradleWalk.norm y W.p a f) := cmp a pa f df
  have pt' : 0<t^2 := by positivity
  constructor
  · intro f df eq
    have h := CradleWalk.minimum (z:=1) V px dp vp pt' df (by rw [one_mul,eq])
    rw [one_pow,one_mul] at h
    have old : 1/10^60 ≤ t*D*CradleWalk.norm x V.p (t^2) p := by
      unfold CradleWalk.norm CradleScale.E CradleScale.wt CradleScale.ev
      rw [mul_sum]
      simpa only [vp,←mul_assoc,←mul_div_assoc] using en
    have nw : 1/10^60 ≤ t*D*(R*(c*CradleWalk.norm y W.p (t^2) f)) :=
      old.trans (mul_le_mul_of_nonneg_left (h.trans (bound _ pt' f df).2) (by positivity))
    have v : (∑ j, (t*z)*W.p j/(y j+t^2)*f.eval (y j)^2) =
        t*z*CradleWalk.norm y W.p (t^2) f := by
      unfold CradleWalk.norm CradleScale.E CradleScale.wt CradleScale.ev
      rw [mul_sum]
      simp only [←mul_assoc,←mul_div_assoc]
    rw [v]
    apply (one_div_le_one_div_of_le (by positivity) big).trans
    unfold z
    field_simp
    linarith only [nw]
  have u : Real.log (2*R) ≤ A := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 2*R by positivity),big,
      show R ≤ R^2 from le_self_pow₀ pr (by decide),pr]
  have h (a b : ℝ) (pa : 0<a) (pb : 0<b) (ab : a ≤ 2*b) (ba : b ≤ 2*a) :=
    (CradleWalk.estimate V W px py pc pr dp vp dq vq bound pa pb ba ab).trans u
  exact abs_le.mpr ⟨by linarith only [h (t^2) (2*t^2) pt' (by positivity) (by linarith) le_rfl],
    h _ _ (by positivity) pt' le_rfl (by linarith)⟩

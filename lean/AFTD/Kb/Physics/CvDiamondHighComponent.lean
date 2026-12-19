import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Physics.CvDiamondCutoffAmplification
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# cv_diamond_high_component

Topic: quantum_mechanics   Node: 80f15a6dbe44

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Let μ be a probability measure on [0,1], p=(√5−1)/2, 0≤e≤b and 0<b<1/100. Say μ dominates (p,u) if for every a≥0 and real c, the mean of max(0,a x+c) is at least p(a u+c). If μ dominates (p,1−e), its independent diamond step dominates (p,1−(4p²+6b)e).
-/

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def ramp (a b x : ℝ) := max 0 (a*x+b)
def dom (μ : Measure ℝ) (r u : ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → r*(a*u+b) ≤ ∫ x, ramp a b x ∂μ

lemma iramp {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    Integrable (fun x => ramp a b (f x)) μ := by
  apply Integrable.of_bound (by unfold ramp; fun_prop) (max 0 ((max a 0)+b))
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ramp a b (f x) from le_max_left _ _)]
  apply max_le_max le_rfl
  have he : a*f x ≤ max a 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1).trans
      (mul_le_of_le_one_right (le_max_right _ _) hx.2)
  linarith only [he]

lemma ir {μ : Measure ℝ} (h : good μ) (a b : ℝ) :
    Integrable (ramp a b) μ := by
  letI := h.1
  exact iramp measurable_id h.2 a b

lemma domSer {μ : Measure ℝ} (h : good μ) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hd : dom μ r u) : dom (series μ) (r^2) (u*u) := by
  letI := h.1
  intro a b ha
  have i : Integrable (fun z => ramp a b (ser z)) (μ.prod μ) := by
    apply iramp mser _ a b
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.2,Measure.quasiMeasurePreserving_snd.ae h.2] with w c d
    exact prod c d
  have hm : Measurable (ramp a b) := by unfold ramp; fun_prop
  unfold series
  rw [integral_map mser.aemeasurable hm.aestronglyMeasurable,integral_prod _ i]
  calc
    _ = r*(r*(a*u*u+b)) := by ring
    _ ≤ r*(∫ x, ramp (a*u) b x ∂μ) := mul_le_mul_of_nonneg_left (hd _ _ (mul_nonneg ha hu)) hr
    _ = ∫ x, r*ramp (a*u) b x ∂μ := (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply integral_mono_ae ((ir h _ _).const_mul r) i.integral_prod_left
      filter_upwards [h.2] with x hx
      have e : (fun y => ramp a b (ser (x,y))) = ramp (a*x) b := by
        funext y; unfold ser ramp; simp [mul_assoc]
      rw [e]
      have k := hd (a*x) b (mul_nonneg ha hx.1)
      unfold ramp
      rw [show a*u*x=a*x*u by ring]
      rcases le_total 0 (a*x*u+b) with g|g
      · rw [max_eq_right g]; exact k
      · rw [max_eq_left g,mul_zero]; exact integral_nonneg (fun _ => le_max_left _ _)

lemma domLine {μ : Measure ℝ} (h : good μ) {r u : ℝ} (hd : dom μ r u)
    (a b c : ℝ) (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Integrable f μ)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, a*x+b ≤ f x) :
    (1-r)*c + r*(a*u+b) ≤ ∫ x, f x ∂μ := by
  letI := h.1
  have e : (∫ x, ramp a (b-c) x ∂μ) ≤ ∫ x, f x - c ∂μ := by
    apply integral_mono_ae (ir h ..) (hf.sub (integrable_const _))
    filter_upwards [h.2] with x hx
    change ramp a (b-c) x ≤ f x - c
    exact max_le (sub_nonneg.mpr (h1 x hx)) (by linarith [h2 x hx])
  rw [integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul] at e
  linarith only [(hd a (b-c) ha).trans e]
end
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
lemma domPar {μ : Measure ℝ} (h : good μ) {r u : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hd : dom μ r u) (a b : ℝ) (ha : 0 ≤ a) :
    2*r*(1-r)*(a*u+b)+r^2*(a*(1-4/3*(1-u)^2)+b) ≤
      ∫ x, ramp a b x ∂((μ.prod μ).map par) := by
  letI := h.1
  have i : Integrable (fun z => ramp a b (par z)) (μ.prod μ) := by
    apply iramp mpar _ a b
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.2,Measure.quasiMeasurePreserving_snd.ae h.2] with w c d
    exact (bounds c d).1
  have hm : Measurable (ramp a b) := by unfold ramp; fun_prop
  rw [integral_map mpar.aemeasurable hm.aestronglyMeasurable,integral_prod _ i]
  let F (x : ℝ) := ∫ y, ramp a b (cv_parallel x y) ∂μ
  let G (x : ℝ) := F x - (1-r)*ramp a b x
  have if' : Integrable F μ := i.integral_prod_left
  have ig : Integrable G μ := if'.sub ((ir h a b).const_mul (1-r))
  have loc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      r*(a*u+b) ≤ G x ∧ r*a*(4/3)*(1-u)*x + r*(a*(1-4/3*(1-u))+b) ≤ G x := by
    have iy : Integrable (fun y => ramp a b (cv_parallel x y)) μ :=
      iramp (by unfold cv_parallel; fun_prop)
        (h.2.mono fun y hy => (bounds hx hy).1) a b
    have c (y) (hy : y ∈ Icc (0:ℝ) 1) : ramp a b x ≤ ramp a b (cv_parallel x y) := by
      have := mul_le_mul_of_nonneg_left ((le_max_left x y).trans (atLeast hx hy)) ha
      exact max_le_max le_rfl (by linarith)
    have j := domLine h hd a b _ ha iy c (by
      intro y hy
      have := mul_le_mul_of_nonneg_left ((le_max_right x y).trans (atLeast hx hy)) ha
      exact le_trans (by linarith : a*y+b ≤ a*cv_parallel x y+b) (le_max_right _ _))
    have k := domLine h hd (a*(4/3)*(1-x)) (a*(1-4/3*(1-x))+b) _
      (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)) iy c (by
        intro y hy
        apply le_trans _ (le_max_right _ _)
        linarith only [mul_le_mul_of_nonneg_left (bounds hx hy).2.2 ha])
    unfold G F
    constructor <;> linarith only [j,k]
  have q := domLine h hd (r*a*(4/3)*(1-u)) (r*(a*(1-4/3*(1-u))+b)) (r*(a*u+b))
    (mul_nonneg (mul_nonneg (mul_nonneg hr.1 ha) (by norm_num)) (sub_nonneg.mpr hu.2))
    ig (fun x hx => (loc x hx).1) (fun x hx => (loc x hx).2)
  unfold G at q
  rw [integral_sub if' ((ir h a b).const_mul _),integral_const_mul] at q
  change _ ≤ ∫ x, F x ∂μ
  linarith only [q,mul_le_mul_of_nonneg_left (hd a b ha) (sub_nonneg.mpr hr.2)]
end DiamondLeak

open DiamondLeak MeasureTheory in
theorem cv_diamond_high_component {μ : Measure ℝ} (h : DiamondLeak.good μ) {e b : ℝ}
    (he : e ∈ Set.Icc (0:ℝ) b) (hb : b ∈ Set.Ioo (0:ℝ) (1/100))
    (hd : DiamondLeak.dom μ DiamondLeak.p (1-e)) :
    DiamondLeak.dom (DiamondLeak.step μ) DiamondLeak.p
      (1-(4*DiamondLeak.p^2+6*b)*e) := by
  letI := h.1
  have hp := DiamondLeak.pBounds.1
  have hp' := DiamondLeak.pBounds.2
  have ep := he.1
  have es := he.2
  have bl := hb.2
  have u : 1-e ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let x := (1-e)*(1-e)
  have x1 : x ≤ 1 := (DiamondLeak.prod u u).2
  have x2 : 1-x ≤ 2*e := by unfold x; nlinarith
  have x3 : (1-x)^2 ≤ 4*(b*e) := by
    nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr x1) x2 2,mul_le_mul_of_nonneg_right es ep]
  have bound : 2*p^2*(1-p^2)*(1-x)+(p^2)^2*(4/3*(1-x)^2) ≤ p*((4*p^2+6*b)*e) := by
    have ph : (p^2)^2 ≤ p := by nlinarith [DiamondLeak.fixed,DiamondLeak.golden.1]
    have e1 : 0 ≤ b*e := mul_nonneg hb.1.le ep
    rw [show 1-p^2=p by linarith [DiamondLeak.golden.1]]
    have hp0 : 0 < p := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left x2 (show 0 ≤ 2*p^2*p by positivity),
      mul_le_mul_of_nonneg_left x3 (sq_nonneg (p^2)),mul_le_mul_of_nonneg_right ph e1,
      mul_nonneg (by linarith : 0 ≤ p) e1]
  intro a c ha
  rw [splitLaw]
  have g := domPar (seriesGood h) (show p^2 ∈ Set.Icc (0:ℝ) 1 from ⟨sq_nonneg _,by nlinarith⟩)
    (DiamondLeak.prod u u) (domSer h (by linarith) u.1 hd) a c ha
  refine le_trans ?_ g
  change _ ≤ 2*p^2*(1-p^2)*(a*x+c)+(p^2)^2*(a*(1-4/3*(1-x)^2)+c)
  linarith only [mul_le_mul_of_nonneg_left bound ha,congrArg (fun t : ℝ => t*(a+c)) DiamondLeak.fixed]

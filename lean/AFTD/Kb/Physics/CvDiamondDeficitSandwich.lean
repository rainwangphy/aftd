import AFTD.Prelude
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Tcs.G

/-!
# cv_diamond_deficit_sandwich

Topic: quantum_mechanics   Node: f796b288ed00

Provenance: helper lemma. Helper for OP-3953 on critical leakage in the random diamond recursion, using the continuous-variable parallel rule from arXiv:2612.01750.

Let μ be any probability measure on the real line supported almost surely in [0,1], with mean u. Take four independent draws A,B,C,D from μ and let the next law be the law of cv_parallel (AB) (CD). The deficit of the next mean from one is between (1−u²)² and (4/3)(1−u²)², inclusively.
-/

namespace DiamondLeak
open MeasureTheory Filter
abbrev Vec := Fin 4 → ℝ
noncomputable def join (v : Vec) := cv_parallel (v 0 * v 1) (v 2 * v 3)
noncomputable def law4 (μ : Measure ℝ) := Measure.pi fun _ : Fin 4 => μ
noncomputable def step (μ : Measure ℝ) := Measure.map join (law4 μ)
noncomputable def mean (μ : Measure ℝ) := ∫ x, x ∂μ
def good (μ : Measure ℝ) := IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1
lemma measurableJoin : Measurable join := by
  unfold join cv_parallel
  fun_prop

lemma prod {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (by norm_num)⟩

lemma bounds {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    cv_parallel x y ∈ Set.Icc (0:ℝ) 1 ∧
    (1-x)*(1-y) ≤ 1-cv_parallel x y ∧ 1-cv_parallel x y ≤ 4/3*((1-x)*(1-y)) := by
  let a := max x y
  let b := (1-x)*(1-y)
  have ha : 0 ≤ a := hx.1.trans (le_max_left _ _)
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have low : 3/4 ≤ a+b := by
    unfold a b
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (y-1/2),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]
  have high : a+b ≤ 1 := by
    unfold a b
    rcases le_total x y with h|h
    · rw [max_eq_right h]; nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
    · rw [max_eq_left h]; nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]
  have h : 0 < a+b := by linarith
  have he : 1-cv_parallel x y = b/(a+b) := by
    change 1-a/(a+b)=_
    field_simp
    ring
  rw [he]
  refine ⟨⟨div_nonneg ha h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
    (le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left high hb]
  · change b ≤ 4/3*b*(a+b)
    nlinarith only [mul_le_mul_of_nonneg_left low hb]

lemma copies {μ : Measure ℝ} (h : good μ) : ∀ᵐ v ∂law4 μ, ∀ i, v i ∈ Set.Icc (0:ℝ) 1 := by
  letI := h.1
  exact ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin 4 => μ) i).quasiMeasurePreserving.ae h.2

lemma nextGood {μ : Measure ℝ} (h : good μ) : good (step μ) := by
  letI := h.1
  haveI : IsProbabilityMeasure (law4 μ) := by unfold law4; infer_instance
  refine ⟨Measure.isProbabilityMeasure_map measurableJoin.aemeasurable,
    (ae_map_iff measurableJoin.aemeasurable measurableSet_Icc).mpr ?_⟩
  filter_upwards [copies h] with v hv
  exact (bounds (prod (hv 0) (hv 1)) (prod (hv 2) (hv 3))).1

lemma integr {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (ha : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

lemma meanBound {μ : Measure ℝ} (h : good μ) : mean μ ∈ Set.Icc (0:ℝ) 1 := by
  letI := h.1
  have hh : Integrable (fun x : ℝ => x) μ := integr measurable_id h.2
  refine ⟨integral_nonneg_of_ae (h.2.mono fun _ hx => hx.1),?_⟩
  simpa [mean] using integral_mono_ae hh (integrable_const (1:ℝ)) (h.2.mono fun _ hx => hx.2)
end DiamondLeak

namespace DiamondLeak
open MeasureTheory
noncomputable def fail (v : Vec) := (1-v 0*v 1)*(1-v 2*v 3)

lemma integrals {μ : Measure ℝ} (h : good μ) :
    Integrable fail (law4 μ) ∧ (∫ v, fail v ∂law4 μ) = (1-(mean μ)^2)^2 := by
  letI := h.1
  haveI : IsProbabilityMeasure (law4 μ) := by unfold law4; infer_instance
  let A := fun v : Vec => v 0*v 1
  let B := fun v : Vec => v 2*v 3
  have ia : Integrable A (law4 μ) := integr (by unfold A; fun_prop)
    ((copies h).mono fun _ hv => prod (hv 0) (hv 1))
  have ib : Integrable B (law4 μ) := integr (by unfold B; fun_prop)
    ((copies h).mono fun _ hv => prod (hv 2) (hv 3))
  have ic : Integrable (fun v => A v * B v) (law4 μ) := integr (by unfold A B; fun_prop)
    ((copies h).mono fun _ hv => prod (prod (hv 0) (hv 1)) (prod (hv 2) (hv 3)))
  have eq : fail = fun v => 1-A v-B v+A v*B v := by funext v; unfold A B fail; ring
  have i1 := integrable_const (μ:=law4 μ) (1:ℝ)
  rw [eq]
  refine ⟨((i1.sub ia).sub ib).add ic,?_⟩
  have ap : (∫ v, A v ∂law4 μ) = mean μ * mean μ := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ)
      (fun i x => if i.val < 2 then x else (1:ℝ))
    simpa [Fin.prod_univ_succ,A,mean,law4] using g
  have bp : (∫ v, B v ∂law4 μ) = mean μ * mean μ := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ)
      (fun i x => if i.val < 2 then (1:ℝ) else x)
    simpa [Fin.prod_univ_succ,B,mean,law4,sq] using g
  have cp : (∫ v, A v * B v ∂law4 μ) = mean μ ^ 4 := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ) (fun _ x => x)
    simpa [Fin.prod_univ_succ,A,B,mean,law4,pow_succ,mul_assoc] using g
  erw [integral_add ((i1.sub ia).sub ib) ic, integral_sub (i1.sub ia) ib, integral_sub i1 ia,
    ap,bp,cp, integral_const,probReal_univ,one_smul]
  ring
end DiamondLeak

open MeasureTheory DiamondLeak in
theorem cv_diamond_deficit_sandwich (μ : MeasureTheory.Measure ℝ) (h : DiamondLeak.good μ) :
    (1-(DiamondLeak.mean μ)^2)^2 ≤ 1-DiamondLeak.mean (DiamondLeak.step μ) ∧
    1-DiamondLeak.mean (DiamondLeak.step μ) ≤ 4/3*(1-(DiamondLeak.mean μ)^2)^2 := by
  letI := h.1
  haveI : IsProbabilityMeasure (DiamondLeak.law4 μ) := by unfold DiamondLeak.law4; infer_instance
  have hj : Integrable DiamondLeak.join (DiamondLeak.law4 μ) := DiamondLeak.integr DiamondLeak.measurableJoin
    ((DiamondLeak.copies h).mono fun _ hv => (DiamondLeak.bounds (DiamondLeak.prod (hv 0) (hv 1)) (DiamondLeak.prod (hv 2) (hv 3))).1)
  have e : 1 - DiamondLeak.mean (DiamondLeak.step μ) = ∫ v, (1-DiamondLeak.join v) ∂DiamondLeak.law4 μ := by
    unfold DiamondLeak.mean DiamondLeak.step
    erw [integral_map DiamondLeak.measurableJoin.aemeasurable measurable_id.aestronglyMeasurable,
      integral_sub (integrable_const _) hj,integral_const,probReal_univ,one_smul]
    rfl
  obtain ⟨ih,eh⟩ := DiamondLeak.integrals h
  have ik := (integrable_const (μ:=DiamondLeak.law4 μ) (1:ℝ)).sub hj
  rw [e,←eh,←integral_const_mul]
  constructor
  · exact integral_mono_ae ih ik ((DiamondLeak.copies h).mono fun _ hv =>
      (DiamondLeak.bounds (DiamondLeak.prod (hv 0) (hv 1)) (DiamondLeak.prod (hv 2) (hv 3))).2.1)
  · exact integral_mono_ae ik (ih.const_mul _) ((DiamondLeak.copies h).mono fun _ hv =>
      (DiamondLeak.bounds (DiamondLeak.prod (hv 0) (hv 1)) (DiamondLeak.prod (hv 2) (hv 3))).2.2)

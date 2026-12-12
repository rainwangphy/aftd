import AFTD.Prelude

/-!
# gaussian_hyperplane_agreement_probability

Topic: approximation   Node: 17f583627bb8

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Section 2.2: the random-hyperplane separation probability arccos(u·v)/π used for Theorem 1.1 (PR-2578); classical

For every d : ℕ and unit vectors u v : Fin d → ℝ (dotProduct u u = 1, dotProduct v v = 1), under the standard Gaussian product measure Measure.pi (fun _ => gaussianReal 0 1) on Fin d → ℝ the set of g with (0 ≤ g·u ↔ 0 ≤ g·v) has real measure 1 − arccos(u·v)/π.
-/

namespace In1850Gauss
open MeasureTheory ProbabilityTheory

theorem gauss_pair_law {d : ℕ} (e1 e2 : Fin d → ℝ) (h1 : dotProduct e1 e1 = 1) (h2 : dotProduct e2 e2 = 1)
    (h12 : dotProduct e1 e2 = 0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (fun x : Fin d → ℝ => (dotProduct x e1, dotProduct x e2))
      = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm : ∀ a : Fin d → ℝ, Measurable (fun x : Fin d → ℝ => dotProduct x a) := fun a =>
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin 2), ∀ x,
      Ψ x = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then dotProduct x e1 else dotProduct x e2) :=
    ⟨_, fun _ => rfl⟩
  have hΨ : Measurable Ψ := by
    have : Ψ = fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then dotProduct x e1 else dotProduct x e2) :=
      funext hΨdef
    rw [this]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ (fun i => ?_))
    by_cases hi : i = 0
    · simpa [hi] using hm e1
    · simpa [hi] using hm e2
  have hsum : ∀ t : EuclideanSpace ℝ (Fin 2),
      ∑ i, (t 0 * e1 i + t 1 * e2 i) ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by
    intro t
    have : ∑ i, (t 0 * e1 i + t 1 * e2 i) ^ 2
        = t 0 ^ 2 * dotProduct e1 e1 + 2 * (t 0 * t 1) * dotProduct e1 e2 + t 1 ^ 2 * dotProduct e2 e2 := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [this, h1, h2, h12]; ring
  have hc : (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map Ψ
      = (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (WithLp.toLp 2) := by
    haveI : IsProbabilityMeasure ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map Ψ) :=
      Measure.isProbabilityMeasure_map hΨ.aemeasurable
    haveI : IsProbabilityMeasure ((Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))) :=
      Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 _).aemeasurable
    apply Measure.ext_of_charFun
    ext t
    have key : charFun ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map Ψ) t
        = charFun ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2))
            (WithLp.toLp 2 (fun i => t 0 * e1 i + t 1 * e2 i)) := by
      rw [charFun_apply, charFun_apply, integral_map hΨ.aemeasurable (by fun_prop),
        integral_map (WithLp.measurable_toLp 2 _).aemeasurable (by fun_prop)]
      congr 1
      ext x
      congr 2
      rw [hΨdef]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
        dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      norm_num
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [key, charFun_pi, charFun_pi]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    have h3 := hsum t
    simp only [PiLp.toLp_apply, Fin.sum_univ_two]
    have h4 : (((∑ i, (t 0 * e1 i + t 1 * e2 i) ^ 2 : ℝ)) : ℂ) = ((t 0 ^ 2 + t 1 ^ 2 : ℝ) : ℂ) := by rw [h3]
    push_cast at h4
    simp
    rw [← Finset.sum_div, h4]; ring
  have hfin := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)).measurable
  have h5 := congrArg (Measure.map (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1))) hc
  rw [Measure.map_map hcoord hΨ, Measure.map_map hcoord (WithLp.measurable_toLp 2 _)] at h5
  have e1' : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) ∘ Ψ
      = (fun x : Fin d → ℝ => (dotProduct x e1, dotProduct x e2)) := by
    funext x; simp [hΨdef]
  have e2' : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) := by
    funext x; rfl
  rw [e1', e2', hfin.map_eq] at h5
  exact h5


theorem gauss_line_law {d : ℕ} (u : Fin d → ℝ) (h1 : dotProduct u u = 1) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x : Fin d → ℝ => dotProduct x u)
      = gaussianReal 0 1 := by
  have hm : Measurable (fun x : Fin d → ℝ => dotProduct x u) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)
  have : IsProbabilityMeasure ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
      (fun x : Fin d → ℝ => dotProduct x u)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  have hsum : ∑ i, (t * u i) ^ 2 = t ^ 2 := by
    have : ∑ i, (t * u i) ^ 2 = t ^ 2 * dotProduct u u := by
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
    rw [this, h1]; ring
  have key : charFun ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x : Fin d → ℝ => dotProduct x u)) t
      = charFun ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2))
          (WithLp.toLp 2 (fun i => t * u i)) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop),
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable (by fun_prop)]
    congr 1
    ext x
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    norm_num
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [key, charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have h4 : (((∑ i, (t * u i) ^ 2 : ℝ)) : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by rw [hsum]
  push_cast at h4
  simp
  rw [← Finset.sum_div, h4]

theorem gauss_prod_polar (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (A : Set ℝ) (hA : MeasurableSet A)
    (h : ∀ r : ℝ, 0 < r → ∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
      ((r * Real.cos φ, r * Real.sin φ) ∈ S ↔ φ ∈ A)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) S =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
          ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ 2 * Real.exp (-(r ^ 2) / 2))) *
        volume (A ∩ Set.Ioo (-Real.pi) Real.pi) := by
  have e := lintegral_comp_polarCoord_symm
    (S.indicator fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)
  rw [Measure.volume_eq_prod ℝ ℝ] at e
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    withDensity_apply _ hS, ← lintegral_indicator hS, ← e]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hcongr : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • S.indicator (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)
          (polarCoord.symm p)
      = (ENNReal.ofReal p.1 * ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ 2 * Real.exp (-(p.1 ^ 2) / 2)))
          * A.indicator 1 p.2 := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    have hsym : polarCoord.symm (r, φ) = (r * Real.cos φ, r * Real.sin φ) := rfl
    have hmem := h r hr φ hφ.1 hφ.2
    rw [hsym, smul_eq_mul]
    by_cases hφA : φ ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hφA), Set.indicator_of_mem hφA]
      simp only [Pi.one_apply, mul_one]
      congr 1
      rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      congr 1
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        linear_combination (r ^ 2) * Real.cos_sq_add_sin_sq φ
      rw [show -(r ^ 2) / 2 = -(r * Real.cos φ) ^ 2 / 2 + -(r * Real.sin φ) ^ 2 / 2 by rw [← hsq]; ring,
        Real.exp_add]
      ring
    · rw [Set.indicator_of_notMem (fun hh => hφA (hmem.mp hh)), Set.indicator_of_notMem hφA]
      simp
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  rw [← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r *
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ 2 * Real.exp (-(r ^ 2) / 2))) (g := A.indicator 1)
      (by fun_prop) ((measurable_one.indicator hA).aemeasurable)]
  rw [lintegral_indicator_one hA, Measure.restrict_apply hA]

theorem gauss_radial_norm :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ 2 * Real.exp (-(r ^ 2) / 2))) * ENNReal.ofReal (2 * Real.pi) = 1 := by
  have h := gauss_prod_polar Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ (by intros; simp)
  rw [measure_univ, Set.univ_inter, Real.volume_Ioo] at h
  have e : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [e] at h
  exact h.symm

theorem wedge_measurable (ψ : ℝ) : MeasurableSet {p : ℝ × ℝ |
    0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2 ↔ 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2} := by
  have ha : MeasurableSet {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hb : MeasurableSet {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2} :=
    measurableSet_le measurable_const (by fun_prop)
  have e : {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2 ↔ 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2}
      = ({p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2} ∩ {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2}) ∪
        ({p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2}ᶜ ∩ {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2}ᶜ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [e]
  exact (ha.inter hb).union (ha.compl.inter hb.compl)

theorem gauss_wedge (ψ : ℝ) (h0 : 0 < ψ) (h1 : ψ < Real.pi / 2) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | 0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2 ↔ 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2}
      = ENNReal.ofReal (1 - 2 * ψ / Real.pi) := by
  have hpi := Real.pi_pos
  have hA : MeasurableSet {φ : ℝ | 0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ)} := by
    have ha : MeasurableSet {φ : ℝ | 0 ≤ Real.cos (φ + ψ)} :=
      measurableSet_le measurable_const (by fun_prop)
    have hb : MeasurableSet {φ : ℝ | 0 ≤ Real.cos (φ - ψ)} :=
      measurableSet_le measurable_const (by fun_prop)
    have e : {φ : ℝ | 0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ)}
        = ({φ : ℝ | 0 ≤ Real.cos (φ + ψ)} ∩ {φ : ℝ | 0 ≤ Real.cos (φ - ψ)}) ∪
          ({φ : ℝ | 0 ≤ Real.cos (φ + ψ)}ᶜ ∩ {φ : ℝ | 0 ≤ Real.cos (φ - ψ)}ᶜ) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [e]
    exact (ha.inter hb).union (ha.compl.inter hb.compl)
  have hpol : ∀ r : ℝ, 0 < r → ∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
      ((r * Real.cos φ, r * Real.sin φ) ∈ {p : ℝ × ℝ |
          0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2 ↔ 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2}
        ↔ φ ∈ {φ : ℝ | 0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ)}) := by
    intro r hr φ _ _
    have e1 : Real.cos ψ * (r * Real.cos φ) - Real.sin ψ * (r * Real.sin φ) = r * Real.cos (φ + ψ) := by
      rw [Real.cos_add]; ring
    have e2 : Real.cos ψ * (r * Real.cos φ) + Real.sin ψ * (r * Real.sin φ) = r * Real.cos (φ - ψ) := by
      rw [Real.cos_sub]; ring
    show (0 ≤ Real.cos ψ * (r * Real.cos φ) - Real.sin ψ * (r * Real.sin φ) ↔
        0 ≤ Real.cos ψ * (r * Real.cos φ) + Real.sin ψ * (r * Real.sin φ)) ↔
      (0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ))
    rw [e1, e2, mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr]
  have hcos : ∀ x : ℝ, -(3 * Real.pi / 2) < x → x < 3 * Real.pi / 2 →
      (0 ≤ Real.cos x ↔ (-(Real.pi / 2) ≤ x ∧ x ≤ Real.pi / 2)) := by
    intro x hx1 hx2
    constructor
    · intro hc
      by_contra hn
      have habs : Real.pi / 2 < |x| := by
        rw [lt_abs]
        by_cases hx : x ≤ Real.pi / 2
        · right
          by_contra h3
          exact hn ⟨by linarith, hx⟩
        · left; linarith
      have hlt : |x| < Real.pi + Real.pi / 2 := by
        rw [abs_lt]; constructor <;> linarith
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt habs hlt
      rw [Real.cos_abs] at hneg
      linarith
    · rintro ⟨ha, hb⟩
      exact Real.cos_nonneg_of_mem_Icc ⟨ha, hb⟩
  have hset : {φ : ℝ | 0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ)} ∩ Set.Ioo (-Real.pi) Real.pi
      = Set.Ioo (-Real.pi) (-(Real.pi / 2) - ψ) ∪
        (Set.Icc (-(Real.pi / 2) + ψ) (Real.pi / 2 - ψ) ∪ Set.Ioo (Real.pi / 2 + ψ) Real.pi) := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨hAφ, hl, hr⟩
      rw [hcos (φ + ψ) (by linarith) (by linarith), hcos (φ - ψ) (by linarith) (by linarith)] at hAφ
      by_cases hq : -(Real.pi / 2) ≤ φ - ψ ∧ φ - ψ ≤ Real.pi / 2
      · have hp := hAφ.mpr hq
        right; left
        exact ⟨by linarith [hq.1], by linarith [hp.2]⟩
      · have hP : ¬(-(Real.pi / 2) ≤ φ + ψ ∧ φ + ψ ≤ Real.pi / 2) := fun hp => hq (hAφ.mp hp)
        by_cases h1' : φ < -(Real.pi / 2) - ψ
        · left; exact ⟨hl, h1'⟩
        · right; right
          refine ⟨?_, hr⟩
          by_contra h2
          have a1 : φ - ψ < -(Real.pi / 2) := by
            by_contra h3
            exact hq ⟨by linarith, by linarith⟩
          have a2 : Real.pi / 2 < φ + ψ := by
            by_contra h3
            exact hP ⟨by linarith, by linarith⟩
          linarith
    · rintro (⟨hl, h1'⟩ | ⟨h1', h2⟩ | ⟨h1', hr⟩)
      · refine ⟨?_, hl, by linarith⟩
        rw [hcos (φ + ψ) (by linarith) (by linarith), hcos (φ - ψ) (by linarith) (by linarith)]
        constructor <;> intro hh <;> exfalso <;> linarith [hh.1]
      · refine ⟨?_, by linarith, by linarith⟩
        rw [hcos (φ + ψ) (by linarith) (by linarith), hcos (φ - ψ) (by linarith) (by linarith)]
        constructor <;> intro _ <;> constructor <;> linarith
      · refine ⟨?_, by linarith, hr⟩
        rw [hcos (φ + ψ) (by linarith) (by linarith), hcos (φ - ψ) (by linarith) (by linarith)]
        constructor <;> intro hh <;> exfalso <;> linarith [hh.2]
  have hvol : volume ({φ : ℝ | 0 ≤ Real.cos (φ + ψ) ↔ 0 ≤ Real.cos (φ - ψ)} ∩ Set.Ioo (-Real.pi) Real.pi)
      = ENNReal.ofReal (2 * Real.pi - 4 * ψ) := by
    have d1 : Disjoint (Set.Ioo (-Real.pi) (-(Real.pi / 2) - ψ))
        (Set.Icc (-(Real.pi / 2) + ψ) (Real.pi / 2 - ψ) ∪ Set.Ioo (Real.pi / 2 + ψ) Real.pi) := by
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_Ioo, Set.mem_Icc, Set.mem_union] at hx hy
      rcases hy with hy | hy <;> linarith [hx.2, hy.1]
    have d2 : Disjoint (Set.Icc (-(Real.pi / 2) + ψ) (Real.pi / 2 - ψ)) (Set.Ioo (Real.pi / 2 + ψ) Real.pi) := by
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_Ioo, Set.mem_Icc] at hx hy
      linarith [hx.2, hy.1]
    rw [hset, measure_union d1 (measurableSet_Icc.union measurableSet_Ioo), measure_union d2 measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Icc, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ Real.pi / 2 - ψ - (-(Real.pi / 2) + ψ))
        (by linarith : (0 : ℝ) ≤ Real.pi - (Real.pi / 2 + ψ)),
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ -(Real.pi / 2) - ψ - -Real.pi)
        (by linarith : (0 : ℝ) ≤ Real.pi / 2 - ψ - (-(Real.pi / 2) + ψ) + (Real.pi - (Real.pi / 2 + ψ)))]
    congr 1; ring
  rw [gauss_prod_polar _ (wedge_measurable ψ) _ hA hpol, hvol]
  have e : ENNReal.ofReal (2 * Real.pi - 4 * ψ)
      = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 - 2 * ψ / Real.pi) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [e, ← mul_assoc, gauss_radial_norm, one_mul]

theorem main {d : ℕ} (u v : Fin d → ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    (MeasureTheory.Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)).real
      {g : Fin d → ℝ | (0 ≤ dotProduct g u) ↔ (0 ≤ dotProduct g v)} =
      1 - Real.arccos (dotProduct u v) / Real.pi := by
  have hm : ∀ a : Fin d → ℝ, Measurable (fun x : Fin d → ℝ => dotProduct x a) := fun a =>
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)
  have hsub : ∑ i, (u i - v i) ^ 2 = 2 - 2 * dotProduct u v := by
    have : ∑ i, (u i - v i) ^ 2 = dotProduct u u - 2 * dotProduct u v + dotProduct v v := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [this, hu, hv]; ring
  have hadd : ∑ i, (u i + v i) ^ 2 = 2 + 2 * dotProduct u v := by
    have : ∑ i, (u i + v i) ^ 2 = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [this, hu, hv]; ring
  have hle1 : dotProduct u v ≤ 1 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (u i - v i))
    linarith
  have hge : -1 ≤ dotProduct u v := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (u i + v i))
    linarith
  rcases eq_or_lt_of_le hle1 with h1 | h1
  · have huv : u = v := by
      funext i
      have h0 : ∑ i, (u i - v i) ^ 2 = 0 := by rw [hsub, h1]; ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - v i))).mp h0 i (Finset.mem_univ i)
      have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      linarith
    subst huv
    simp [h1]
  rcases eq_or_lt_of_le hge with h2 | h2
  · have huv : v = -u := by
      funext i
      have h0 : ∑ i, (u i + v i) ^ 2 = 0 := by rw [hadd, ← h2]; ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i + v i))).mp h0 i (Finset.mem_univ i)
      have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
      simp only [Pi.neg_apply]
      linarith
    have hline := gauss_line_law u hu
    have hnull : (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) {x : Fin d → ℝ | dotProduct x u = 0} = 0 := by
      have e : {x : Fin d → ℝ | dotProduct x u = 0} = (fun x : Fin d → ℝ => dotProduct x u) ⁻¹' {0} := rfl
      rw [e, ← Measure.map_apply (hm u) (measurableSet_singleton 0), hline]
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (measure_singleton 0)
    have hsubset : {x : Fin d → ℝ | (0 ≤ dotProduct x u) ↔ (0 ≤ dotProduct x v)} ⊆
        {x : Fin d → ℝ | dotProduct x u = 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [huv, dotProduct_neg] at hx
      by_cases h : 0 ≤ dotProduct x u
      · have := hx.mp h; linarith
      · have := hx.mpr (by linarith); exact absurd this h
    have h0 := measure_mono_null hsubset hnull
    rw [Measure.real, h0, ← h2, Real.arccos_neg_one]
    simp [Real.pi_ne_zero]
  · obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = Real.arccos (dotProduct u v) / 2 := ⟨_, rfl⟩
    have hθ0 : 0 < Real.arccos (dotProduct u v) := Real.arccos_pos.mpr h1
    have hθπ : Real.arccos (dotProduct u v) < Real.pi := Real.arccos_lt_pi.mpr h2
    have hψ0 : 0 < ψ := by rw [hψ]; linarith
    have hψ1 : ψ < Real.pi / 2 := by rw [hψ]; linarith
    have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ1⟩
    have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos])
    have hc' : Real.cos ψ ≠ 0 := hc.ne'
    have hs' : Real.sin ψ ≠ 0 := hs.ne'
    have hcos2 : Real.cos (2 * ψ) = dotProduct u v := by
      rw [hψ, mul_div_cancel₀ _ (two_ne_zero)]
      exact Real.cos_arccos hge hle1
    have hcc : 2 * Real.cos ψ ^ 2 = 1 + dotProduct u v := by
      rw [← hcos2, Real.cos_two_mul]; ring
    have hss : 2 * Real.sin ψ ^ 2 = 1 - dotProduct u v := by
      have := Real.sin_sq_add_cos_sq ψ
      linarith
    obtain ⟨e1, he1⟩ : ∃ e1 : Fin d → ℝ, ∀ i, e1 i = (u i + v i) / (2 * Real.cos ψ) := ⟨_, fun _ => rfl⟩
    obtain ⟨e2, he2⟩ : ∃ e2 : Fin d → ℝ, ∀ i, e2 i = (v i - u i) / (2 * Real.sin ψ) := ⟨_, fun _ => rfl⟩
    have h11 : dotProduct e1 e1 = 1 := by
      have : dotProduct e1 e1 = (∑ i, (u i + v i) ^ 2) / (2 * Real.cos ψ) ^ 2 := by
        simp only [dotProduct, he1, Finset.sum_div]
        apply Finset.sum_congr rfl; intros; ring
      rw [this, hadd, div_eq_one_iff_eq (by positivity)]
      linarith
    have h22 : dotProduct e2 e2 = 1 := by
      have : dotProduct e2 e2 = (∑ i, (u i - v i) ^ 2) / (2 * Real.sin ψ) ^ 2 := by
        simp only [dotProduct, he2, Finset.sum_div]
        apply Finset.sum_congr rfl; intros; ring
      rw [this, hsub, div_eq_one_iff_eq (by positivity)]
      linarith
    have h12 : dotProduct e1 e2 = 0 := by
      have : dotProduct e1 e2 = (dotProduct v v - dotProduct u u) / ((2 * Real.cos ψ) * (2 * Real.sin ψ)) := by
        simp only [dotProduct, he1, he2, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intros; ring
      rw [this, hu, hv]; simp
    have hpair := gauss_pair_law e1 e2 h11 h22 h12
    have hXu : ∀ x : Fin d → ℝ, dotProduct x u = Real.cos ψ * dotProduct x e1 - Real.sin ψ * dotProduct x e2 := by
      intro x
      simp only [dotProduct, he1, he2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intros; field_simp; ring
    have hXv : ∀ x : Fin d → ℝ, dotProduct x v = Real.cos ψ * dotProduct x e1 + Real.sin ψ * dotProduct x e2 := by
      intro x
      simp only [dotProduct, he1, he2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; field_simp; ring
    have hset : {x : Fin d → ℝ | (0 ≤ dotProduct x u) ↔ (0 ≤ dotProduct x v)}
        = (fun x : Fin d → ℝ => (dotProduct x e1, dotProduct x e2)) ⁻¹' {p : ℝ × ℝ |
          0 ≤ Real.cos ψ * p.1 - Real.sin ψ * p.2 ↔ 0 ≤ Real.cos ψ * p.1 + Real.sin ψ * p.2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hXu x, hXv x]
    have hmp : Measurable (fun x : Fin d → ℝ => (dotProduct x e1, dotProduct x e2)) := (hm e1).prodMk (hm e2)
    have hnn : 0 ≤ 1 - 2 * ψ / Real.pi := by
      have : 2 * ψ / Real.pi < 1 := by rw [div_lt_one Real.pi_pos]; linarith
      linarith
    rw [hset, Measure.real, ← Measure.map_apply hmp (wedge_measurable ψ), hpair, gauss_wedge ψ hψ0 hψ1,
      ENNReal.toReal_ofReal hnn, hψ]
    ring

end In1850Gauss

theorem gaussian_hyperplane_agreement_probability {d : ℕ} (u v : Fin d → ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    (MeasureTheory.Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)).real
      {g : Fin d → ℝ | (0 ≤ dotProduct g u) ↔ (0 ≤ dotProduct g v)} =
      1 - Real.arccos (dotProduct u v) / Real.pi := by
  exact In1850Gauss.main u v hu hv

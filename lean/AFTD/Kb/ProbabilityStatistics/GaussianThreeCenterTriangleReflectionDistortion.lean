import AFTD.Prelude
import AFTD.Kb.ProbabilityStatistics.GaussianThreeCenterDistortion

/-!
# gaussian_three_center_triangle_reflection_distortion

Topic: estimation   Node: 39df4e6f67e1

Provenance: helper lemma. arXiv:2611.36858

For any positive variance ratio $t > 0$ and real numbers $a, b, c$, the triangular codebook $\{(-a, c), (0, -b), (a, c)\}$ and its vertical reflection $\{(-a, -c), (0, b), (a, -c)\}$ achieve equal Gaussian quantization distortion $D_t$.
-/

/-- Vertical reflection leaves the Gaussian three-center distortion of an axis-symmetric triangle invariant. -/
theorem gaussian_three_center_triangle_reflection_distortion (t : ℝ) (ht : 0 < t) (a b c : ℝ) :
    gaussian_three_center_distortion t ht {(-a, -c), (0, b), (a, -c)} =
    gaussian_three_center_distortion t ht {(-a, c), (0, -b), (a, c)} := by
  let C : Finset (ℝ × ℝ) := {(-a, c), (0, -b), (a, c)}
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  have hC' : ({(-a, -c), (0, b), (a, -c)} : Finset (ℝ × ℝ)) = C.image R := by
    dsimp [C, R]
    ext p
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact ⟨(-a, c), Or.inl rfl, by simp [h]⟩
      · exact ⟨(0, -b), Or.inr (Or.inl rfl), by simp [h]⟩
      · exact ⟨(a, c), Or.inr (Or.inr rfl), by simp [h]⟩
    · rintro ⟨q, hq, hqp⟩
      rcases hq with h | h | h
      · rw [← hqp]; simp [h]
      · rw [← hqp]; simp [h]
      · rw [← hqp]; simp [h]
  have hCne : C.Nonempty := by simp [C]
  have hImgne : (C.image R).Nonempty := hCne.image R
  letI : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.gaussianReal 0 ⟨t, ht.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  let μ : MeasureTheory.Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 1).prod
      (ProbabilityTheory.gaussianReal 0 ⟨t, ht.le⟩)
  have hR : MeasureTheory.MeasurePreserving R μ μ := by
    dsimp [R, μ]
    have hneg : MeasureTheory.MeasurePreserving (fun y : ℝ => -y)
        (ProbabilityTheory.gaussianReal 0 ⟨t, ht.le⟩)
        (ProbabilityTheory.gaussianReal 0 ⟨t, ht.le⟩) := by
      refine ⟨by fun_prop, ?_⟩
      simpa using
        (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := ⟨t, ht.le⟩))
    have hid : MeasureTheory.MeasurePreserving id
        (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.MeasurePreserving.id _
    have hprod := hid.prod hneg
    have hfun : (fun p : ℝ × ℝ => (p.1, -p.2)) = Prod.map id (fun y : ℝ => -y) := by
      funext p; cases p; rfl
    simpa [hfun] using hprod
  have hEmb : MeasurableEmbedding R := by
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)
    have hfun : R = ⇑e := by
      funext p; rfl
    simpa [hfun] using e.measurableEmbedding
  have hpt : ∀ x : ℝ × ℝ,
      (if h : (C.image R).Nonempty then
        (C.image R).inf' h (fun z => (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) else 0)
      = (if h : C.Nonempty then
        C.inf' h (fun z => ((R x).1 - z.1) ^ 2 + ((R x).2 - z.2) ^ 2) else 0) := by
    intro x
    rw [dif_pos hImgne, dif_pos hCne]
    rw [Finset.inf'_image]
    apply Finset.inf'_congr hCne rfl
    intro z hz
    simp only [Function.comp_apply, R]
    ring
  unfold gaussian_three_center_distortion
  rw [hC']
  calc
    (∫ x, (if h : (C.image R).Nonempty then
        (C.image R).inf' h (fun z => (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) else 0) ∂μ)
        = ∫ x, (if h : C.Nonempty then
            C.inf' h (fun z => ((R x).1 - z.1) ^ 2 + ((R x).2 - z.2) ^ 2) else 0) ∂μ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          exact hpt x
    _ = ∫ x, (if h : C.Nonempty then
            C.inf' h (fun z => (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) else 0) ∂μ := by
          exact hR.integral_comp hEmb
            (fun y => if h : C.Nonempty then
              C.inf' h (fun z => (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) else 0)

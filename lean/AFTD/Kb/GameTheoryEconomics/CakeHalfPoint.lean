import AFTD.Prelude
import AFTD.Kb.Tcs.Order

/-!
# cake_half_point

Topic: fair_division   Node: 3deca414f9e6

Provenance: helper lemma. Intermediate value theorem; step for cut and choose

For a nonatomic probability measure on the real line that gives [0,1] measure one, some y in [0,1] cuts off an interval [0,y] of measure exactly one half.
-/

theorem cake_half_point (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ] (h : μ (Set.Icc 0 1) = 1) :
    ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ μ.real (Set.Icc 0 y) = 1/2 := by
  have hc : Continuous fun y => μ.real (Set.Iic y) := by
    have := (ProbabilityTheory.cdf μ).right_continuous
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ∀ y, μ.real (Set.Iic y) = ProbabilityTheory.cdf μ y := fun y => (ProbabilityTheory.cdf_eq_real μ y).symm
    simp_rw [h1]
    rw [(ProbabilityTheory.cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (ProbabilityTheory.cdf μ).rightLim_eq]
    have h2 := (ProbabilityTheory.cdf μ).measure_singleton x
    rw [ProbabilityTheory.measure_cdf, MeasureTheory.measure_singleton] at h2
    have h3 := (ProbabilityTheory.cdf μ).mono.leftLim_le (le_refl x)
    have := ENNReal.ofReal_eq_zero.1 h2.symm
    linarith
  have h0 : μ.real (Set.Iio 0) = 0 := by
    have : μ (Set.Iio 0) ≤ μ (Set.Icc 0 1)ᶜ := MeasureTheory.measure_mono (by intro x hx; simp at *; intro h; linarith)
    rw [MeasureTheory.prob_compl_eq_zero_iff measurableSet_Icc |>.2 h] at this
    simp [MeasureTheory.Measure.real, le_antisymm this bot_le]
  have key : ∀ y, 0 ≤ y → μ.real (Set.Iic y) = μ.real (Set.Icc 0 y) := by
    intro y hy
    have : Set.Iic y = Set.Iio 0 ∪ Set.Icc 0 y := by ext z; simp; constructor <;> intro h <;> [exact (lt_or_ge z 0).imp id (fun h' => ⟨h', h⟩); rcases h with h | h <;> linarith [h]]
    rw [this, MeasureTheory.measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; simp at *; linarith) measurableSet_Icc, h0, zero_add]
  have ha : μ.real (Set.Iic 0) = 0 := by rw [key 0 le_rfl]; simp [MeasureTheory.Measure.real]
  have hb : μ.real (Set.Iic 1) = 1 := by rw [key 1 zero_le_one]; simp [MeasureTheory.Measure.real, h]
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc zero_le_one hc.continuousOn (show (1/2:ℝ) ∈ _ by rw [ha, hb]; constructor <;> norm_num)
  exact ⟨y, hy.1, hy.2, by rw [← key y hy.1]; exact hy'⟩

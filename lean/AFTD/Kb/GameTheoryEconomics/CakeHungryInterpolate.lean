import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeHungryProfile
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_hungry_interpolate

Topic: fair_division   Node: a370486c845d

Provenance: helper lemma. OP-4379, auxiliary step for cake_cut_minimax_threshold. Uses the mass game and the finite table method of cake_finite_query_game_criterion.

Every normalized finite table with positions from zero to one, containing both endpoints and strictly increasing in each row, is realized by a hungry cake profile at the listed cumulative values.
-/

open MeasureTheory Set in
theorem cake_hungry_interpolate {n : ℕ} (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (f : Fin n → ℝ → ℝ)
    (fz : ∀ i, f i 0 = 0) (fo : ∀ i, f i 1 = 1)
    (h : ∀ i, StrictMonoOn (f i) (↑s : Set ℝ)) :
    ∃ μ : Fin n → MeasureTheory.Measure ℝ, cake_hungry_profile μ ∧
      ∀ i x, x ∈ s → (μ i).real (Set.Icc 0 x) = f i x := by
  classical
  have row (i : Fin n) : ∃ m : Measure ℝ, IsProbabilityMeasure m ∧
      NullSingletonClass m ∧ m (Icc 0 1) = 1 ∧
      (∀ x y, 0 ≤ x → x < y → y ≤ 1 → 0 < m.real (Icc x y)) ∧
      ∀ x ∈ s, m.real (Icc 0 x) = f i x := by
    let P := (s ×ˢ s).filter fun p => p.1 < p.2
    have pair {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) : (x,y) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,lt⟩
    obtain ⟨⟨a,b⟩,hab,hmin⟩ := P.exists_min_image (fun p => f i p.2 - f i p.1)
      ⟨_,pair h0 h1 zero_lt_one⟩
    obtain ⟨hp,lt⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    let d := (f i b - f i a) / 2
    have d0 : 0 < d := half_pos (sub_pos.mpr (h i ha hb lt))
    have d1 : 0 < 1 - d := by
      have aux : f i b - f i a ≤ f i 1 - f i 0 := hmin _ (pair h0 h1 zero_lt_one)
      rw [fo,fz] at aux
      unfold d
      linarith
    let g := fun x => (f i x - d*x) / (1-d)
    have mono : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → g x ≤ g y := by
      intro x hx y hy xy
      rcases xy.eq_or_lt with rfl|lt
      · exact le_rfl
      have bound : f i b - f i a ≤ f i y - f i x := hmin _ (pair hx hy lt)
      have diff := mul_le_mul_of_nonneg_left (show y-x ≤ 1 by
        linarith [(hs x hx).1,(hs y hy).2]) d0.le
      apply div_le_div_of_nonneg_right _ d1.le
      have gap : f i b - f i a = 2*d := by unfold d; ring
      linarith
    have gz : g 0 = 0 := by simp [g,fz]
    have go : g 1 = 1 := by simp [g,fo,d1.ne']
    have bounds (x : ℝ) (hx : x ∈ s) : 0 ≤ g x ∧ g x ≤ 1 :=
      ⟨gz.symm.trans_le (mono _ h0 _ hx (hs x hx).1),
        (mono _ hx _ h1 (hs x hx).2).trans_eq go⟩
    obtain ⟨ν,hpν,hnν,hcν,hν⟩ := CakeBack.interpolate s id g mono
      ⟨0,h0,rfl,gz⟩ ⟨1,h1,rfl,go⟩ bounds
    let U := (volume : Measure ℝ).restrict (Icc 0 1)
    have hu : U univ = 1 := by simp [U,Real.volume_Icc]
    have hc : U (Icc 0 1) = 1 := by simp [U,Real.volume_Icc]
    have : IsProbabilityMeasure U := ⟨hu⟩
    let m := ENNReal.ofReal d • U + ENNReal.ofReal (1-d) • ν
    have wt : ENNReal.ofReal d + ENNReal.ofReal (1-d) = 1 := by
      rw [← ENNReal.ofReal_add d0.le d1.le,add_sub_cancel,ENNReal.ofReal_one]
    have val (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
        m.real (Icc x y) = d*(y-x) + (1-d)*ν.real (Icc x y) := by
      have sub : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx hy
      have fin (c : ℝ) (M : Measure ℝ) [IsProbabilityMeasure M] :
          (ENNReal.ofReal c • M) (Icc x y) ≠ ⊤ := by
        rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      unfold m
      rw [measureReal_add_apply (fin d U) (fin (1-d) ν),
        measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal d0.le,ENNReal.toReal_ofReal d1.le]
      unfold U
      rw [measureReal_restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left sub,
        Real.volume_real_Icc_of_le hxy]
    refine ⟨m,⟨?_⟩,⟨?_⟩,?_,?_,?_⟩
    · simpa only [m,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using wt
    · intro x
      simp only [m,Measure.add_apply,Measure.smul_apply,measure_singleton,smul_zero,add_zero]
    · simpa only [m,Measure.add_apply,Measure.smul_apply,smul_eq_mul,hc,hcν,mul_one] using wt
    · intro x y hx hxy hy
      rw [val x y hx hxy.le hy]
      exact add_pos_of_pos_of_nonneg (mul_pos d0 (sub_pos.mpr hxy))
        (mul_nonneg d1.le measureReal_nonneg)
    intro x hx
    have hxν : ν.real (Icc 0 x) = g x := by
      simpa only [id_eq,gz,sub_zero,max_eq_right (bounds x hx).1] using hν _ h0 _ hx
    rw [val 0 x le_rfl (hs x hx).1 (hs x hx).2,hxν,sub_zero]
    unfold g
    rw [mul_div_cancel₀ _ d1.ne',add_sub_cancel]
  choose μ hm using row
  exact ⟨μ,⟨fun i => ⟨(hm i).1,(hm i).2.1,(hm i).2.2.1⟩,
    fun i => (hm i).2.2.2.1⟩,fun i => (hm i).2.2.2.2⟩

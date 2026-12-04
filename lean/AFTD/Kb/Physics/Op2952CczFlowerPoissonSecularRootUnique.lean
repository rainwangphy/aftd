import AFTD.Prelude

/-!
# op_2952_ccz_flower_poisson_secular_root_unique

Topic: quantum_mechanics   Node: 6fe3efde37bd

Provenance: helper lemma. Supporting lemma for OP-2952, establishing existence and uniqueness of the positive secular root for arXiv:2506.20075

For every positive scaling parameter c > 0, there exists a unique positive real number L > 0 satisfying exp(-c) * (1 + 3*c^2/(4*L)) * (exp(3*c/4) + (3*c^2/16)/(L + (3*c/4)*exp(-3*c/4))) = 1.
-/

lemma op_2952_ccz_flower_poisson_secular_root_unique_exp_neg_c_mul_exp_three_c_div_four (c : ℝ) :
    Real.exp (-c) * Real.exp (3 * c / 4) = Real.exp (-c / 4) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma op_2952_ccz_flower_poisson_secular_root_unique_exp_prod_gt_one (c : ℝ) :
    1 < Real.exp (-c / 4) * (1 + Real.exp (c / 4)) := by
  have : Real.exp (-c / 4) * Real.exp (c / 4) = 1 := by
    rw [← Real.exp_add]
    have : -c / 4 + c / 4 = 0 := by ring
    rw [this, Real.exp_zero]
  calc 1 < Real.exp (-c / 4) + 1 := by linarith [Real.exp_pos (-c / 4)]
  _ = Real.exp (-c / 4) + Real.exp (-c / 4) * Real.exp (c / 4) := by rw [this]
  _ = Real.exp (-c / 4) * (1 + Real.exp (c / 4)) := by ring

lemma op_2952_ccz_flower_poisson_secular_root_unique_a_val (c : ℝ) (hc : 0 < c) :
    3 * c ^ 2 / (4 * (3 * c ^ 2 / 4 * Real.exp (-c / 4))) = Real.exp (c / 4) := by
  have : c ≠ 0 := by positivity
  have h_inv : (Real.exp (-c / 4))⁻¹ = Real.exp (c / 4) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have : 3 * c ^ 2 / (4 * (3 * c ^ 2 / 4 * Real.exp (-c / 4))) = (Real.exp (-c / 4))⁻¹ := by
    field_simp
  rw [this, h_inv]

lemma op_2952_ccz_flower_poisson_secular_root_unique_f_a_gt_one (c : ℝ) (hc : 0 < c) :
    1 < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * (3 * c ^ 2 / 4 * Real.exp (-c / 4)))) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) /
          ((3 * c ^ 2 / 4 * Real.exp (-c / 4)) + (3 * c / 4) * Real.exp (-3 * c / 4))) := by
  set a := 3 * c ^ 2 / 4 * Real.exp (-c / 4)
  have ha_pos : 0 < a := by positivity
  have h_sec : Real.exp (3 * c / 4) < Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (a + (3 * c / 4) * Real.exp (-3 * c / 4)) := by
    have : 0 < (3 * c ^ 2 / 16) / (a + (3 * c / 4) * Real.exp (-3 * c / 4)) := by positivity
    linarith
  have h_first : 1 + 3 * c ^ 2 / (4 * a) = 1 + Real.exp (c / 4) := by
    rw [op_2952_ccz_flower_poisson_secular_root_unique_a_val c hc]
  have h_prod : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * a)) * Real.exp (3 * c / 4) <
      Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * a)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (a + (3 * c / 4) * Real.exp (-3 * c / 4))) := by
    have : 0 < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * a)) := by positivity
    exact mul_lt_mul_of_pos_left h_sec this
  have h_eq : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * a)) * Real.exp (3 * c / 4) =
      Real.exp (-c / 4) * (1 + Real.exp (c / 4)) := by
    calc Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * a)) * Real.exp (3 * c / 4)
      _ = (Real.exp (-c) * Real.exp (3 * c / 4)) * (1 + 3 * c ^ 2 / (4 * a)) := by ring
      _ = Real.exp (-c / 4) * (1 + 3 * c ^ 2 / (4 * a)) := by
        rw [op_2952_ccz_flower_poisson_secular_root_unique_exp_neg_c_mul_exp_three_c_div_four]
      _ = Real.exp (-c / 4) * (1 + Real.exp (c / 4)) := by rw [h_first]
  rw [h_eq] at h_prod
  exact (op_2952_ccz_flower_poisson_secular_root_unique_exp_prod_gt_one c).trans h_prod

lemma op_2952_ccz_flower_poisson_secular_root_unique_product_bound (c L : ℝ) (hc : 0 < c) (hL1 : 1 ≤ L) (hLb : (60 * c + 9 * c ^ 3) / 16 ≤ L) :
    (1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L)) ≤ 1 + c / 4 := by
  have hL_pos : 0 < L := by linarith
  have h1 : 9 * c ^ 4 / (64 * L ^ 2) ≤ 9 * c ^ 4 / (64 * L) := by
    have hc4 : 0 ≤ 9 * c ^ 4 := by positivity
    have h_den : 64 * L ≤ 64 * L ^ 2 := by nlinarith
    have h_den_pos : 0 < 64 * L := by linarith
    exact div_le_div_of_nonneg_left hc4 h_den_pos h_den
  have h_exp : (1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L)) =
      1 + (60 * c ^ 2) / (64 * L) + 9 * c ^ 4 / (64 * L ^ 2) := by
    ring
  have h_sum : 1 + (60 * c ^ 2) / (64 * L) + 9 * c ^ 4 / (64 * L ^ 2) ≤
      1 + (60 * c ^ 2 + 9 * c ^ 4) / (64 * L) := by
    rw [add_div]
    linarith
  have h_div : (60 * c ^ 2 + 9 * c ^ 4) / (64 * L) ≤ c / 4 := by
    have h_eq : (60 * c ^ 2 + 9 * c ^ 4) / (64 * L) = (60 * c + 9 * c ^ 3) / 16 * (c / (4 * L)) := by
      ring
    have : 0 ≤ c / (4 * L) := by positivity
    have h_step : (60 * c + 9 * c ^ 3) / 16 * (c / (4 * L)) ≤ L * (c / (4 * L)) := by
      nlinarith
    have h_L_cancel : L * (c / (4 * L)) = c / 4 := by
      field_simp
    linarith
  linarith

lemma op_2952_ccz_flower_poisson_secular_root_unique_second_factor_le (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4)) ≤
      Real.exp (3 * c / 4) * (1 + 3 * c ^ 2 / (16 * L)) := by
  have hk_pos : 0 < (3 * c / 4) * Real.exp (-3 * c / 4) := by positivity
  have h_den : L ≤ L + (3 * c / 4) * Real.exp (-3 * c / 4) := by linarith
  have hc2 : 0 ≤ 3 * c ^ 2 / 16 := by positivity
  have h_div : (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4)) ≤ (3 * c ^ 2 / 16) / L :=
    div_le_div_of_nonneg_left hc2 hL h_den
  have h_exp_ge_one : 1 ≤ Real.exp (3 * c / 4) := by
    have : 0 ≤ 3 * c / 4 := by positivity
    exact Real.one_le_exp this
  have h_div_le : (3 * c ^ 2 / 16) / L ≤ Real.exp (3 * c / 4) * ((3 * c ^ 2 / 16) / L) := by
    have : 0 ≤ (3 * c ^ 2 / 16) / L := by positivity
    calc (3 * c ^ 2 / 16) / L
      _ = 1 * ((3 * c ^ 2 / 16) / L) := by ring
      _ ≤ Real.exp (3 * c / 4) * ((3 * c ^ 2 / 16) / L) := by nlinarith
  calc Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))
    _ ≤ Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / L := by linarith
    _ ≤ Real.exp (3 * c / 4) + Real.exp (3 * c / 4) * ((3 * c ^ 2 / 16) / L) := by linarith
    _ = Real.exp (3 * c / 4) * (1 + 3 * c ^ 2 / (16 * L)) := by ring

lemma op_2952_ccz_flower_poisson_secular_root_unique_f_b_le_one (c L : ℝ) (hc : 0 < c) (hL1 : 1 ≤ L) (hLb : (60 * c + 9 * c ^ 3) / 16 ≤ L) :
    Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) ≤ 1 := by
  have hL_pos : 0 < L := by linarith
  have h2 := op_2952_ccz_flower_poisson_secular_root_unique_second_factor_le c L hc hL_pos
  have h_bound1 : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) ≤
      Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
        (Real.exp (3 * c / 4) * (1 + 3 * c ^ 2 / (16 * L))) := by
    have : 0 ≤ Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) := by positivity
    exact mul_le_mul_of_nonneg_left h2 this
  have h_alg : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
        (Real.exp (3 * c / 4) * (1 + 3 * c ^ 2 / (16 * L))) =
      Real.exp (-c / 4) * ((1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L))) := by
    calc Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * (Real.exp (3 * c / 4) * (1 + 3 * c ^ 2 / (16 * L)))
      _ = (Real.exp (-c) * Real.exp (3 * c / 4)) * ((1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L))) := by ring
      _ = Real.exp (-c / 4) * ((1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L))) := by
        rw [op_2952_ccz_flower_poisson_secular_root_unique_exp_neg_c_mul_exp_three_c_div_four]
  have h_prod := op_2952_ccz_flower_poisson_secular_root_unique_product_bound c L hc hL1 hLb
  have h_exp_c4 : 1 + c / 4 ≤ Real.exp (c / 4) := by
    have := Real.add_one_le_exp (c / 4)
    linarith
  have h_prod_exp : (1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L)) ≤ Real.exp (c / 4) :=
    h_prod.trans h_exp_c4
  have h_exp_neg_pos : 0 ≤ Real.exp (-c / 4) := by positivity
  have h_bound2 : Real.exp (-c / 4) * ((1 + 3 * c ^ 2 / (4 * L)) * (1 + 3 * c ^ 2 / (16 * L))) ≤
      Real.exp (-c / 4) * Real.exp (c / 4) :=
    mul_le_mul_of_nonneg_left h_prod_exp h_exp_neg_pos
  have h_exp_one : Real.exp (-c / 4) * Real.exp (c / 4) = 1 := by
    rw [← Real.exp_add]
    have : -c / 4 + c / 4 = 0 := by ring
    rw [this, Real.exp_zero]
  linarith

theorem op_2952_ccz_flower_poisson_secular_root_unique_strictAnti (c : ℝ) (hc : 0 < c) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L₂) :
    Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L₂)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₂ + (3 * c / 4) * Real.exp (-3 * c / 4))) <
      Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L₁)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₁ + (3 * c / 4) * Real.exp (-3 * c / 4))) := by
  have hL₂ : 0 < L₂ := hL₁.trans hL
  have hc2 : 0 < 3 * c ^ 2 := by positivity
  have hc3 : 0 < 3 * c ^ 2 / 16 := by positivity
  have hk3 : 0 < (3 * c / 4) * Real.exp (-3 * c / 4) := by positivity
  have hu : 1 + 3 * c ^ 2 / (4 * L₂) < 1 + 3 * c ^ 2 / (4 * L₁) := by
    gcongr
  have hv : Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₂ + (3 * c / 4) * Real.exp (-3 * c / 4)) <
      Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₁ + (3 * c / 4) * Real.exp (-3 * c / 4)) := by
    gcongr
  have hu_pos : 0 < 1 + 3 * c ^ 2 / (4 * L₂) := by positivity
  have hv_pos : 0 < Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₂ + (3 * c / 4) * Real.exp (-3 * c / 4)) := by positivity
  have hmul : (1 + 3 * c ^ 2 / (4 * L₂)) *
      (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₂ + (3 * c / 4) * Real.exp (-3 * c / 4))) <
      (1 + 3 * c ^ 2 / (4 * L₁)) *
      (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₁ + (3 * c / 4) * Real.exp (-3 * c / 4))) :=
    mul_lt_mul hu hv.le hv_pos (hu_pos.trans hu).le
  have hA_pos : 0 < Real.exp (-c) := Real.exp_pos _
  simpa [mul_assoc] using mul_lt_mul_of_pos_left hmul hA_pos

lemma op_2952_ccz_flower_poisson_secular_root_unique_inj (c : ℝ) (hc : 0 < c) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h₁ : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L₁)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₁ + (3 * c / 4) * Real.exp (-3 * c / 4))) = 1)
    (h₂ : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L₂)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L₂ + (3 * c / 4) * Real.exp (-3 * c / 4))) = 1) :
    L₁ = L₂ := by
  rcases lt_trichotomy L₁ L₂ with h | h | h
  · have := op_2952_ccz_flower_poisson_secular_root_unique_strictAnti c hc hL₁ h
    linarith
  · exact h
  · have := op_2952_ccz_flower_poisson_secular_root_unique_strictAnti c hc hL₂ h
    linarith

/-- For any c > 0, there exists a unique positive root L > 0 of the CCZ flower Poisson secular equation. -/
theorem op_2952_ccz_flower_poisson_secular_root_unique
    (c : ℝ) (hc : 0 < c) :
    ∃! L : ℝ, 0 < L ∧
      Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
        (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) = 1 := by
  set f := fun L : ℝ =>
    Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
      (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4)))
  set a := 3 * c ^ 2 / 4 * Real.exp (-c / 4)
  set b := a + 1 + (60 * c + 9 * c ^ 3) / 16
  have ha_pos : 0 < a := by positivity
  have h_pos2 : 0 < (60 * c + 9 * c ^ 3) / 16 := by positivity
  have hab : a ≤ b := by dsimp [b]; linarith
  have hb1 : 1 ≤ b := by dsimp [b]; linarith
  have hbb : (60 * c + 9 * c ^ 3) / 16 ≤ b := by dsimp [b]; linarith
  have hcont : ContinuousOn f (Set.Icc a b) := by
    refine (continuousOn_const.mul (continuousOn_const.add ?_)).mul (continuousOn_const.add ?_)
    · apply continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      intro x hx
      dsimp
      have : 0 < x := ha_pos.trans_le hx.1
      positivity
    · apply continuousOn_const.div (continuousOn_id.add continuousOn_const)
      intro x hx
      dsimp
      have : 0 < x := ha_pos.trans_le hx.1
      positivity
  have hfa : 1 ≤ f a := (op_2952_ccz_flower_poisson_secular_root_unique_f_a_gt_one c hc).le
  have hfb : f b ≤ 1 := op_2952_ccz_flower_poisson_secular_root_unique_f_b_le_one c b hc hb1 hbb
  have hivt := intermediate_value_Icc' hab hcont
  have hone_mem : (1 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hfb, hfa⟩
  have hex : ∃ L ∈ Set.Icc a b, f L = 1 := by
    rcases hivt hone_mem with ⟨L, hL, heq⟩
    exact ⟨L, hL, heq⟩
  rcases hex with ⟨L, hL, heq⟩
  have hL_pos : 0 < L := ha_pos.trans_le hL.1
  refine ⟨L, ⟨hL_pos, heq⟩, ?_⟩
  rintro y ⟨hy_pos, hyeq⟩
  exact op_2952_ccz_flower_poisson_secular_root_unique_inj c hc hy_pos hL_pos hyeq heq

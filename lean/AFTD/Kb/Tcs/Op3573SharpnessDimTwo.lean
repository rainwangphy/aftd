import AFTD.Prelude

/-!
# op_3573_sharpness_dim_two

Topic: combinatorics   Node: 76b5885b7a05

Provenance: helper lemma. arXiv:2612.17907, Section 1

For every real exponent p > 0, there exists a finite subgroup G of the 2-dimensional flat torus Fin 2 → AddCircle (1 : ℝ) of order exactly 5 that is equilateral under the product ℓ_p metric (satisfying (∑ j : Fin 2, (dist (x j) 0)^p)^(1/p) = d for some d > 0 and all nonzero x ∈ G).
-/

noncomputable def op_3573_sharpness_dim_two_psi : ZMod 5 →+ Fin 2 → AddCircle (1 : ℝ) where
  toFun a := ![ZMod.toAddCircle a, ZMod.toAddCircle (2 * a)]
  map_zero' := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [mul_add]

lemma op_3573_sharpness_dim_two_psi_injective :
    Function.Injective op_3573_sharpness_dim_two_psi := by
  intro a b h
  have h0 : op_3573_sharpness_dim_two_psi a 0 = op_3573_sharpness_dim_two_psi b 0 := by rw [h]
  exact ZMod.toAddCircle_inj.mp h0

lemma op_3573_sharpness_dim_two_norm1 : ‖ZMod.toAddCircle (1 : ZMod 5)‖ = (1 : ℝ) / 5 := by
  have h1 : (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) := by rfl
  rw [h1, ZMod.toAddCircle_natCast 1]
  have hp : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @AddCircle.norm_div_natCast 1 hp 1 5
  norm_num at h; norm_cast

lemma op_3573_sharpness_dim_two_norm2 : ‖ZMod.toAddCircle (2 : ZMod 5)‖ = (2 : ℝ) / 5 := by
  have h1 : (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) := by rfl
  rw [h1, ZMod.toAddCircle_natCast 2]
  have hp : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @AddCircle.norm_div_natCast 1 hp 2 5
  norm_num at h; norm_cast

lemma op_3573_sharpness_dim_two_norm3 : ‖ZMod.toAddCircle (3 : ZMod 5)‖ = (2 : ℝ) / 5 := by
  have h1 : (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) := by rfl
  rw [h1, ZMod.toAddCircle_natCast 3]
  have hp : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @AddCircle.norm_div_natCast 1 hp 3 5
  norm_num at h; norm_cast

lemma op_3573_sharpness_dim_two_norm4 : ‖ZMod.toAddCircle (4 : ZMod 5)‖ = (1 : ℝ) / 5 := by
  have h1 : (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) := by rfl
  rw [h1, ZMod.toAddCircle_natCast 4]
  have hp : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @AddCircle.norm_div_natCast 1 hp 4 5
  norm_num at h; norm_cast

lemma op_3573_sharpness_dim_two_cases (a : ZMod 5) (ha : a ≠ 0) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  revert a ha
  decide

lemma op_3573_sharpness_dim_two_sum (p : ℝ) (a : ZMod 5) (ha : a ≠ 0) :
    ∑ j : Fin 2, (dist (op_3573_sharpness_dim_two_psi a j) 0) ^ p =
      ((1 : ℝ) / 5) ^ p + ((2 : ℝ) / 5) ^ p := by
  rw [Fin.sum_univ_two]
  simp only [dist_zero_right]
  rcases op_3573_sharpness_dim_two_cases a ha with rfl | rfl | rfl | rfl
  · rw [show op_3573_sharpness_dim_two_psi 1 0 = ZMod.toAddCircle (1 : ZMod 5) from rfl,
        show op_3573_sharpness_dim_two_psi 1 1 = ZMod.toAddCircle (2 : ZMod 5) from rfl,
        op_3573_sharpness_dim_two_norm1, op_3573_sharpness_dim_two_norm2]
  · rw [show op_3573_sharpness_dim_two_psi 2 0 = ZMod.toAddCircle (2 : ZMod 5) from rfl,
        show op_3573_sharpness_dim_two_psi 2 1 = ZMod.toAddCircle (4 : ZMod 5) from rfl,
        op_3573_sharpness_dim_two_norm2, op_3573_sharpness_dim_two_norm4, add_comm]
  · rw [show op_3573_sharpness_dim_two_psi 3 0 = ZMod.toAddCircle (3 : ZMod 5) from rfl,
        show op_3573_sharpness_dim_two_psi 3 1 = ZMod.toAddCircle (1 : ZMod 5) from rfl,
        op_3573_sharpness_dim_two_norm3, op_3573_sharpness_dim_two_norm1, add_comm]
  · rw [show op_3573_sharpness_dim_two_psi 4 0 = ZMod.toAddCircle (4 : ZMod 5) from rfl,
        show op_3573_sharpness_dim_two_psi 4 1 = ZMod.toAddCircle (3 : ZMod 5) from rfl,
        op_3573_sharpness_dim_two_norm4, op_3573_sharpness_dim_two_norm3]

/-- In dimension 2, the bound 2n + 1 = 5 is attained by an equilateral subgroup for every p > 0. -/
theorem op_3573_sharpness_dim_two (p : ℝ) (hp : 0 < p) :
    ∃ (G : AddSubgroup (Fin 2 → AddCircle (1 : ℝ))),
      ∃ (_ : Fintype G),
        (∃ d > 0, ∀ x ∈ G, x ≠ 0 → (∑ j : Fin 2, (dist (x j) 0) ^ p) ^ (1 / p) = d) ∧
        Fintype.card G = 5 := by
  have _ := hp
  refine ⟨op_3573_sharpness_dim_two_psi.range, inferInstance, ?_, ?_⟩
  · set d := (((1 : ℝ) / 5) ^ p + ((2 : ℝ) / 5) ^ p) ^ (1 / p)
    have hd_pos : 0 < d := by
      have h1 : (0 : ℝ) < ((1 : ℝ) / 5) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      have h2 : (0 : ℝ) < ((2 : ℝ) / 5) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      exact Real.rpow_pos_of_pos (add_pos h1 h2) (1 / p)
    refine ⟨d, hd_pos, ?_⟩
    intro x hx hx0
    rcases AddMonoidHom.mem_range.mp hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 op_3573_sharpness_dim_two_psi.map_zero
    rw [op_3573_sharpness_dim_two_sum p a ha0]
  · have eqv := (AddMonoidHom.ofInjective op_3573_sharpness_dim_two_psi_injective).toEquiv
    rw [← Fintype.card_congr eqv]
    exact ZMod.card 5

import AFTD.Prelude

/-!
# op_3573_sharpness_dim_one

Topic: combinatorics   Node: da3dc4a1bd57

Provenance: helper lemma. arXiv:2612.17907, Section 1

For every real exponent p > 0, there exists a finite subgroup G of the 1-dimensional flat torus Fin 1 → AddCircle (1 : ℝ) of order exactly 3 that is equilateral under the product ℓ_p metric (satisfying (∑ j : Fin 1, (dist (x j) 0)^p)^(1/p) = d for some d > 0 and all nonzero x ∈ G).
-/

open AddCircle

noncomputable def op_3573_phi : ZMod 3 →+ (Fin 1 → AddCircle (1 : ℝ)) where
  toFun a j := ZMod.toAddCircle a
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

lemma op_3573_phi_injective : Function.Injective op_3573_phi := by
  intro a b h
  have h0 : op_3573_phi a 0 = op_3573_phi b 0 := congr_fun h 0
  exact (ZMod.toAddCircle_inj).mp h0

noncomputable def op_3573_phiEquiv : ZMod 3 ≃+ op_3573_phi.range :=
  AddMonoidHom.ofInjective op_3573_phi_injective

lemma op_3573_norm_toAddCircle_one : ‖(ZMod.toAddCircle (1 : ZMod 3) : AddCircle (1 : ℝ))‖ = (1 : ℝ) / 3 := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @norm_div_natCast (1 : ℝ) this 1 3
  have h1 : (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) := rfl
  rw [h1, ZMod.toAddCircle_natCast]
  push_cast at h ⊢
  rw [mul_one] at h
  norm_num at h
  rw [h]

lemma op_3573_norm_toAddCircle_two : ‖(ZMod.toAddCircle (2 : ZMod 3) : AddCircle (1 : ℝ))‖ = (1 : ℝ) / 3 := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have h := @norm_div_natCast (1 : ℝ) this 2 3
  have h2 : (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) := rfl
  rw [h2, ZMod.toAddCircle_natCast]
  push_cast at h ⊢
  rw [mul_one] at h
  norm_num at h
  rw [h]

lemma op_3573_norm_toAddCircle_ne_zero (a : ZMod 3) (ha : a ≠ 0) :
    ‖(ZMod.toAddCircle a : AddCircle (1 : ℝ))‖ = (1 : ℝ) / 3 := by
  fin_cases a
  · contradiction
  · exact op_3573_norm_toAddCircle_one
  · exact op_3573_norm_toAddCircle_two

/-- In dimension 1, the bound 2n + 1 = 3 is attained by an equilateral subgroup for every p > 0. -/
theorem op_3573_sharpness_dim_one (p : ℝ) (hp : 0 < p) :
    ∃ (G : AddSubgroup (Fin 1 → AddCircle (1 : ℝ))),
      ∃ (_ : Fintype G),
        (∃ d > 0, ∀ x ∈ G, x ≠ 0 → (∑ j : Fin 1, (dist (x j) 0) ^ p) ^ (1 / p) = d) ∧
        Fintype.card G = 3 := by
  refine ⟨op_3573_phi.range, inferInstance, ?_, ?_⟩
  · refine ⟨(1 : ℝ) / 3, by norm_num, ?_⟩
    intro x hx hx0
    rcases AddMonoidHom.mem_range.mp hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 op_3573_phi.map_zero
    rw [Fin.sum_univ_one]
    have hdist : dist (op_3573_phi a 0) 0 = (1 : ℝ) / 3 := by
      rw [dist_zero_right]
      change ‖ZMod.toAddCircle a‖ = (1 : ℝ) / 3
      exact op_3573_norm_toAddCircle_ne_zero a ha0
    rw [hdist]
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
    rw [← Real.rpow_mul hpos, mul_one_div_cancel hp.ne', Real.rpow_one]
  · exact (Fintype.card_congr op_3573_phiEquiv.toEquiv).symm.trans (ZMod.card 3)

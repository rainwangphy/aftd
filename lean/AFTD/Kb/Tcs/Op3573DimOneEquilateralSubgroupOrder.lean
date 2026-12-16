import AFTD.Prelude

/-!
# op_3573_dim_one_equilateral_subgroup_order

Topic: combinatorics   Node: 32f27b47dfeb

Provenance: helper lemma. arXiv:2612.17907 after Thm 1.2

For every real exponent p ≥ 3, every finite subgroup G of the 1-dimensional flat torus Fin 1 → AddCircle (1 : ℝ) that is equilateral under the product ℓ_p metric (having (∑ j : Fin 1, (dist (x j) 0)^p)^(1/p) = d > 0 for all nonzero x ∈ G) has cardinality at most 3.
-/

open AddCircle Int

private lemma op_3573_dim_one_equilateral_subgroup_order_aux_norm
    {y : UnitAddCircle} {d : ℝ} (hd : 0 < d) (hy : ‖y‖ = d) :
    y = (d : UnitAddCircle) ∨ y = ((-d : ℝ) : UnitAddCircle) := by
  obtain ⟨x, hxeq⟩ := Quotient.exists_rep y
  subst hxeq
  rw [UnitAddCircle.norm_eq] at hy
  have hx : x - (round x : ℝ) = d ∨ x - (round x : ℝ) = -d :=
    (abs_eq hd.le).mp hy
  have hround : ((round x : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨round x, ?_⟩
    simp
  have hsub : (x : UnitAddCircle) = ((x - (round x : ℝ) : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_sub]
    rw [hround]
    simp
  rcases hx with h | h
  · left
    change (x : UnitAddCircle) = (d : UnitAddCircle)
    rw [hsub, h]
  · right
    change (x : UnitAddCircle) = ((-d : ℝ) : UnitAddCircle)
    rw [hsub, h]

/-- In dimension 1, every finite equilateral subgroup under the ℓ_p metric has order at most 3 for all p ≥ 3. -/
theorem op_3573_dim_one_equilateral_subgroup_order
    (p : ℝ) (hp : 3 ≤ p)
    (G : AddSubgroup (Fin 1 → AddCircle (1 : ℝ))) [Fintype G]
    (hG : ∃ d > 0, ∀ x ∈ G, x ≠ 0 → (∑ j : Fin 1, (dist (x j) 0) ^ p) ^ (1 / p) = d) :
    Fintype.card G ≤ 3 := by
  obtain ⟨d, hd, hGd⟩ := hG
  have hp_pos : 0 < p := by linarith
  let f : G → UnitAddCircle := fun x => (x : Fin 1 → UnitAddCircle) 0
  have hf_inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact h
  let T : Finset UnitAddCircle := {0, (d : UnitAddCircle), ((-d : ℝ) : UnitAddCircle)}
  have hsubset : Finset.univ.image f ⊆ T := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, -, rfl⟩ := hy
    by_cases hx0 : (x : Fin 1 → UnitAddCircle) = 0
    · have : f x = 0 := by
        unfold f
        rw [hx0]
        rfl
      rw [this]
      simp [T]
    · have hxexpr := hGd (x : Fin 1 → UnitAddCircle) x.property hx0
      have hnonneg : 0 ≤ dist ((x : Fin 1 → UnitAddCircle) 0) 0 := dist_nonneg
      have hexpr : (∑ j : Fin 1, (dist ((x : Fin 1 → UnitAddCircle) j) 0) ^ p) ^ (1 / p)
          = dist ((x : Fin 1 → UnitAddCircle) 0) 0 := by
        rw [Fin.sum_univ_one, ← Real.rpow_mul hnonneg p (1 / p),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hdist : dist ((x : Fin 1 → UnitAddCircle) 0) 0 = d := by
        rw [← hexpr]
        exact hxexpr
      have hnorm : ‖f x‖ = d := by
        unfold f
        rwa [dist_eq_norm, sub_zero] at hdist
      rcases op_3573_dim_one_equilateral_subgroup_order_aux_norm hd hnorm with h | h
      · rw [h]
        simp [T]
      · rw [h]
        simp [T]
  have hTcard : T.card ≤ 3 := by
    simpa [T] using (Finset.card_le_three (a := (0 : UnitAddCircle))
      (b := (d : UnitAddCircle)) (c := ((-d : ℝ) : UnitAddCircle)))
  have himagecard : (Finset.univ.image f).card = Fintype.card G := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  calc
    Fintype.card G = (Finset.univ.image f).card := himagecard.symm
    _ ≤ T.card := Finset.card_le_card hsubset
    _ ≤ 3 := hTcard

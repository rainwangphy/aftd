import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_2486_partial_goods_le_agents

Topic: fair_division   Node: fd6a7c70220b

Provenance: helper lemma. arXiv:2609.15085; folklore

For any number of indivisible goods m at most the number of agents n (with n ≥ 1), every instance with nonnegative additive valuations u admits a complete 1-MMS allocation σ.
-/

/-- Every instance with at most as many goods as agents admits a complete 1-MMS allocation under nonnegative additive valuations. -/
theorem op_2486_partial_goods_le_agents (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin n, is_alpha_mms_goods 1 u σ := by
  let σ : Fin m → Fin n := fun g => ⟨g.1, lt_of_lt_of_le g.2 hmn⟩
  use σ
  dsimp [is_alpha_mms_goods]
  intro i
  rw [one_mul]
  have h_nonneg : ∀ S, 0 ≤ additive_valuation (u i) S := by
    intro S
    dsimp [additive_valuation]
    exact Finset.sum_nonneg fun g _ => hu i g
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m → Fin n) := inferInstance
  dsimp [maximin_share]
  apply ciSup_le
  intro P
  by_cases hsurj : Function.Surjective P
  · have h1 : Fintype.card (Fin n) ≤ Fintype.card (Fin m) := Fintype.card_le_of_surjective P hsurj
    simp only [Fintype.card_fin] at h1
    have hmeq : m = n := by omega
    have hi : i.1 < m := by omega
    let g : Fin m := ⟨i.1, hi⟩
    have hinj : Function.Injective P := by
      subst hmeq
      exact Finite.injective_iff_surjective.mpr hsurj
    have hP_bundle : bundle_of P (P g) = {g} := by
      ext x
      simp [bundle_of, hinj.eq_iff]
    have hσ_bundle : bundle_of σ i = {g} := by
      ext x
      simp [bundle_of, σ]
      constructor
      · intro hx
        ext
        exact congrArg (fun y : Fin n => y.1) hx
      · rintro rfl
        rfl
    have h_eq : additive_valuation (u i) (bundle_of P (P g)) = additive_valuation (u i) (bundle_of σ i) := by
      rw [hP_bundle, hσ_bundle]
    refine le_trans ?_ (le_of_eq h_eq)
    apply ciInf_le
    exact (Set.finite_range _).bddBelow
  · dsimp [Function.Surjective] at hsurj
    push Not at hsurj
    rcases hsurj with ⟨k, hk⟩
    have hk_empty : bundle_of P k = ∅ := by
      ext x
      simp [bundle_of, hk x]
    have h_val_empty : additive_valuation (u i) (bundle_of P k) = 0 := by
      rw [hk_empty]
      simp [additive_valuation]
    refine le_trans ?_ (h_val_empty.symm ▸ h_nonneg (bundle_of σ i))
    apply ciInf_le
    exact (Set.finite_range _).bddBelow

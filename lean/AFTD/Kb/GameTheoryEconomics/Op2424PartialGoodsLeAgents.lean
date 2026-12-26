import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Op2486PartialGoodsLeAgents
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# op_2424_partial_goods_le_agents

Topic: fair_division   Node: aa8a3468a88f

Provenance: original. Related work: arXiv:2611.33052, (1-ε)-MMS Allocations

For any natural numbers n ≥ 1 and m ≤ n, and any profile of nonnegative additive valuations u : Fin n → Fin m → ℝ of the n agents over the m indivisible goods, there exists a complete allocation σ : Fin m → Fin n that is envy-free up to one good (is_ef1_goods) and achieves the exact 1-maximin share guarantee (is_alpha_mms_goods 1).
-/

/-- Simultaneous EF1 and exact 1-MMS allocation when the number of goods is at most the number of agents. -/
theorem op_2424_partial_goods_le_agents (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin n, is_ef1_goods u σ ∧ is_alpha_mms_goods 1 u σ := by
  let σ : Fin m → Fin n := fun g => ⟨g.1, lt_of_lt_of_le g.2 hmn⟩
  have hinj : Function.Injective σ := by
    intro a b h
    ext
    exact congrArg (fun (x : Fin n) => x.1) h
  refine ⟨σ, ?_, ?_⟩
  · intro i j
    by_cases h_empty : bundle_of σ j = ∅
    · left
      rw [h_empty]
      dsimp [additive_valuation]
      exact Finset.sum_nonneg fun g _ => hu i g
    · right
      have h_nonempty : (bundle_of σ j).Nonempty := Finset.nonempty_iff_ne_empty.mpr h_empty
      obtain ⟨g, hg⟩ := h_nonempty
      refine ⟨g, hg, ?_⟩
      have herase : (bundle_of σ j).erase g = ∅ := by
        ext x
        simp only [Finset.mem_erase, bundle_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hne, hx⟩
        have hg_eq : σ g = j := by
          simpa [bundle_of] using hg
        exact hne (hinj (hx.trans hg_eq.symm))
      rw [herase]
      dsimp [additive_valuation]
      exact Finset.sum_nonneg fun x _ => hu i x
  · dsimp [is_alpha_mms_goods]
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
      have hinjP : Function.Injective P := by
        subst hmeq
        exact Finite.injective_iff_surjective.mpr hsurj
      have hP_bundle : bundle_of P (P g) = {g} := by
        ext x
        simp [bundle_of, hinjP.eq_iff]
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

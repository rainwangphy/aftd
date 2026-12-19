import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# is_alpha_epmms_goods_zero

Topic: fair_division   Node: 534dfb9bb038

Provenance: helper lemma. arXiv:2612.28336 Def 2.1

When there are zero goods, every allocation to n ≥ 2 agents is α-EPMMS for any approximation factor α.
-/

/-- With zero goods, the empty allocation is α-EPMMS for any α and any n ≥ 2 agents. -/
theorem is_alpha_epmms_goods_zero (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (u : Fin n → Fin 0 → ℝ) (σ : Fin 0 → Fin n) :
    is_alpha_epmms_goods α u σ := by
  unfold is_alpha_epmms_goods
  intro i
  have hb : bundle_of σ i = ∅ := by
    simp [bundle_of]
  have hv : additive_valuation (u i) (∅ : Finset (Fin 0)) = 0 := by
    simp [additive_valuation]
  have hpms : pairwise_maximin_share (additive_valuation (u i)) (∅ : Finset (Fin 0)) = 0 := by
    unfold pairwise_maximin_share
    let U : Unique {T : Finset (Fin 0) // T ≤ (∅ : Finset (Fin 0))} :=
      { default := ⟨∅, by simp⟩
        uniq := by
          intro T
          apply Subtype.ext
          exact Finset.subset_empty.mp T.2 }
    letI := U
    rw [ciSup_unique]
    change min (additive_valuation (u i) (∅ : Finset (Fin 0)))
      (additive_valuation (u i) (∅ \ ∅)) = 0
    simp [hv]
  refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
  · intro j₁ j₂ h
    simp
  · ext x
    simp [hb]
  · intro j
    rw [hb]
    simp only [Finset.union_empty, hpms, hv]
    simp

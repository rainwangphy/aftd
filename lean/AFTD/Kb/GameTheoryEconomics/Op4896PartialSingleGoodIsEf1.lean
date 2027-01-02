import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# op_4896_partial_single_good_is_ef1

Topic: fair_division   Node: c36b86321819

Provenance: helper lemma. folklore

For two agents dividing a single indivisible good (Fin 1) with nonnegative additive utilities (0 ≤ u i g for all i and g), every allocation σ : Fin 1 → Fin 2 satisfies envy-freeness up to one good (is_ef1_goods u σ).
-/

/-- For two agents dividing a single indivisible good, every allocation is EF1. -/
theorem op_4896_partial_single_good_is_ef1 (u : Fin 2 → Fin 1 → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (σ : Fin 1 → Fin 2) :
    is_ef1_goods u σ := by
  intro i j
  have h_nonneg : ∀ s : Finset (Fin 1), 0 ≤ additive_valuation (u i) s := by
    intro s
    dsimp [additive_valuation]
    exact Finset.sum_nonneg (fun x _ => hu i x)
  by_cases hj : (0 : Fin 1) ∈ bundle_of σ j
  · right
    use 0
    refine ⟨hj, ?_⟩
    have he : (bundle_of σ j).erase 0 = ∅ := by
      ext x
      simp
      intro h
      exact (h (Subsingleton.elim x 0)).elim
    rw [he]
    simp only [additive_valuation, Finset.sum_empty]
    exact h_nonneg (bundle_of σ i)
  · left
    have he : bundle_of σ j = ∅ := by
      ext x
      simp
      have : x = 0 := Subsingleton.elim x 0
      subst this
      exact hj
    rw [he]
    simp only [additive_valuation, Finset.sum_empty]
    exact h_nonneg (bundle_of σ i)

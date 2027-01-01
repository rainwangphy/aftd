import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaxGoodOutside
import AFTD.Kb.GameTheoryEconomics.MaxChoreInside

/-!
# is_prop1_mixed

Topic: fair_division   Node: 595b23aa918c

Provenance: formalization of a published result. Source: arXiv:2612.48210 Definition 2.1

An allocation σ : Fin m → Fin n of items Fin m to n agents with valuations v : Fin n → Fin m → ℝ is PROP1 for mixed manna if for every agent i : Fin n, additive_valuation (v i) Finset.univ / n ≤ additive_valuation (v i) (bundle_of σ i) + max (max_good_outside (v i) (bundle_of σ i)) (max_chore_inside (v i) (bundle_of σ i)).
-/

/-- PROP1 for mixed manna: each agent receives at least 1/n of the total value up to one good or chore. -/
def is_prop1_mixed {m n : ℕ} (v : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := ∀ i : Fin n,
    additive_valuation (v i) Finset.univ / n ≤
      additive_valuation (v i) (bundle_of σ i) +
        max (max_good_outside (v i) (bundle_of σ i)) (max_chore_inside (v i) (bundle_of σ i))

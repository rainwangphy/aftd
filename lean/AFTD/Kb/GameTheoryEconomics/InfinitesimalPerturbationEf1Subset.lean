import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsSingleValuePerturbation
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods

/-!
# infinitesimal_perturbation_ef1_subset

Topic: fair_division   Node: da9437f41914

Provenance: formalization of a published result. Source: arXiv:2612.18859:Obs 2.2

Observation 2.2 of arXiv:2612.18859: If v' is a single-value perturbation of an additive valuation profile v that preserves all strict inequalities between bundle valuations (for every agent i and all subsets of goods S, T, if additive_valuation (v i) S < additive_valuation (v i) T then additive_valuation (v' i) S < additive_valuation (v' i) T), then every allocation B that is EF1 under v' is also EF1 under v.
-/

/-- Under an order-theoretically infinitesimal single-value perturbation, any EF1 allocation remains EF1 under the original valuation profile. -/
theorem infinitesimal_perturbation_ef1_subset {m n : ℕ}
  (v v' : Fin n → Fin m → ℝ)
  (hpert : is_single_value_perturbation v v' ∧
    ∀ i : Fin n, ∀ S T : Finset (Fin m),
      additive_valuation (v i) S < additive_valuation (v i) T →
      additive_valuation (v' i) S < additive_valuation (v' i) T)
  (B : Fin m → Fin n) (hB : is_ef1_goods v' B) : is_ef1_goods v B := by
  intro i j
  obtain (h1 | ⟨g, hg, h2⟩) := hB i j
  · left
    by_contra! h
    have := hpert.2 i (bundle_of B i) (bundle_of B j) h
    linarith
  · right
    refine ⟨g, hg, ?_⟩
    by_contra! h
    have := hpert.2 i (bundle_of B i) ((bundle_of B j).erase g) h
    linarith

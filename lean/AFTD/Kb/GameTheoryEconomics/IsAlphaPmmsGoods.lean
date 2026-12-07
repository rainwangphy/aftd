import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# is_alpha_pmms_goods

Topic: fair_division   Node: c348fe86d73b

Provenance: formalization of a published result. Source: arXiv:2612.06515, Def. 2.3

An allocation σ of goods Fin m to agents Fin n is α-PMMS for additive valuations u if for every pair of distinct agents i and j, agent i values her bundle at least α times her pairwise maximin share of the union of their bundles.
-/

/-- An allocation is α-PMMS if every agent's bundle is worth at least α times her pairwise maximin share against any other agent. -/
def is_alpha_pmms_goods {m n : ℕ} (α : ℝ) (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := ∀ i j : Fin n, i ≠ j →
    α * pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ bundle_of σ j) ≤
      additive_valuation (u i) (bundle_of σ i)

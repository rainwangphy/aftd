import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# is_alpha_epmms_goods

Topic: fair_division   Node: 25a61e4b3a59

Provenance: formalization of a published result. Source: arXiv:2612.28336 Def 2.1

An allocation σ of m goods to n agents is α-EPMMS for additive valuations u if for every agent i, there exists a partition C of the goods outside i's bundle into n - 1 bundles such that for every bundle C_j in the partition, agent i values her bundle at least α times her pairwise maximin share of the union of her bundle and C_j.
-/

/-- An allocation is α-EPMMS if each agent can partition the remaining goods into n - 1 bundles so that her bundle is α-satisfactory toward each part. -/
def is_alpha_epmms_goods {m n : ℕ} (α : ℝ) (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ i : Fin n, ∃ C : Fin (n - 1) → Finset (Fin m),
    (∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ → Disjoint (C j₁) (C j₂)) ∧
    Finset.univ.biUnion C = Finset.univ \ bundle_of σ i ∧
    ∀ j : Fin (n - 1), α * pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j) ≤
      additive_valuation (u i) (bundle_of σ i)

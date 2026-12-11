import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_alpha_pmms

Topic: fair_division   Node: a73bb56e61eb

Provenance: formalization of a published result. Source: arXiv:2612.14349 Def. 1

An allocation σ of m goods to n agents is α-PMMS for valuation profile v if for all distinct agents i and j, agent i's valuation of her bundle is at least α times her pairwise maximin share of the union of bundles of i and j.
-/

/-- An allocation is alpha-PMMS for valuations v if each agent values her bundle at least alpha times her pairwise maximin share against any rival. -/
def is_alpha_pmms {m n : ℕ} (α : ℝ) (v : Fin n → Finset (Fin m) → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    α * pairwise_maximin_share (v i) (bundle_of σ i ∪ bundle_of σ j) ≤ v i (bundle_of σ i)

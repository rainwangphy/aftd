import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_lottery_mms_fair

Topic: fair_division   Node: 396eb0c377e0

Provenance: formalization of a published result. Source: OP-3523

An instance of fair division with two agents admits an (α, β)-lottery MMS allocation if there exists a probability distribution p in the standard simplex over complete allocations such that in every allocation in the support of p, each agent receives at least an α-fraction of her maximin share, and the expected valuation of each agent's bundle is at least a β-fraction of her maximin share.
-/

/-- A two-agent instance admits an (α, β)-lottery MMS allocation if there is a lottery giving each agent at least α of her MMS ex post and at least β of her MMS in expectation. -/
def is_lottery_mms_fair {m : ℕ} (v : Fin 2 → Finset (Fin m) → ℝ) (α β : ℝ) : Prop := ∃ p : (Fin m → Fin 2) → ℝ, p ∈ stdSimplex ℝ (Fin m → Fin 2) ∧
    (∀ σ, 0 < p σ → ∀ i : Fin 2, α * pairwise_maximin_share (v i) Finset.univ ≤ v i (bundle_of σ i)) ∧
    (∀ i : Fin 2, β * pairwise_maximin_share (v i) Finset.univ ≤ ∑ σ, p σ * v i (bundle_of σ i))

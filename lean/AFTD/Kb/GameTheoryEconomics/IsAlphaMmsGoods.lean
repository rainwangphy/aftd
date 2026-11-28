import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_alpha_mms_goods

Topic: fair_division   Node: 2ff5af716ae6

Provenance: formalization of a published result. Source: arXiv:2611.33052, Section 1

An allocation is α-MMS for additive goods valuations if every agent receives a bundle worth at least α times her n-way maximin share.
-/

/-- An allocation σ of m goods among n agents is α-MMS for additive valuations u if each agent i receives a bundle worth at least α times her n-way maximin share. -/
def is_alpha_mms_goods {m n : ℕ} (α : ℝ) (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := ∀ i : Fin n, α * maximin_share (additive_valuation (u i)) n ≤ additive_valuation (u i) (bundle_of σ i)

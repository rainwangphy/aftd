import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_mms_guarantee

Topic: fair_division   Node: 5bebe6e4be85

Provenance: formalization of a published result. Source: Constant-MMS allocations with subadditive valuations, arXiv:2612.31277, Section 1

For n agents and any finite number m of indivisible goods, whenever every valuation is zero on the empty set, monotone and subadditive, some complete allocation gives each agent a bundle worth at least r times their maximin share.
-/

def subadditive_mms_guarantee (r : ℝ) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
    (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
      ∃ σ : Fin m → Fin n, ∀ i, r * maximin_share (v i) n ≤ v i (bundle_of σ i)

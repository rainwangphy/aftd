import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ApsShare
import AFTD.Kb.GameTheoryEconomics.IsTotalMarginMaximizing
import AFTD.Kb.GameTheoryEconomics.IsXos

/-!
# aps_margin_guarantee

Topic: fair_division   Node: da79d9c36dbb

Provenance: formalization of a published result. Source: scout/2612-42896-approximate-aps-allocations-for-xos-valuations-by-maximizin.md:36

The margin-APS guarantee holds for ratio ρ if for all finite non-empty item sets M and agent sets N with positive entitlements summing to 1 and XOS valuations, every partial allocation and permissible price vector maximizing total margin at ratio ρ gives each agent a bundle of value at least ρ times her AnyPrice share.
-/

/-- Property that every margin-maximizing allocation guarantees ratio ρ of AnyPrice share. -/
def aps_margin_guarantee (ρ : ℝ) : Prop :=
  ∀ {M N : Type} [Fintype M] [DecidableEq M] [Nonempty M] [Fintype N] [Nonempty N],
    ∀ (b : N → ℝ) (_ : ∀ i, 0 < b i) (_ : ∑ i, b i = 1)
      (v : N → Finset M → ℝ) (_ : ∀ i, is_xos (v i))
      (A : N → Finset M) (p : M → ℝ),
      is_total_margin_maximizing v b ρ A p →
      ∀ i, ρ * aps_share (v i) (b i) ≤ v i (A i)

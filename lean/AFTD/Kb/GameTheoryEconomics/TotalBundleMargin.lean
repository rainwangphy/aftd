import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ApsShare
import AFTD.Kb.GameTheoryEconomics.BundleMargin

/-!
# total_bundle_margin

Topic: fair_division   Node: b0db40064642

Provenance: formalization of a published result. Source: scout/2612-42896-approximate-aps-allocations-for-xos-valuations-by-maximizin.md:152

The total margin of a partial allocation A and price vector p at approximation ratio ρ is the sum over all agents i of their bundle margins with target ρ times their AnyPrice share.
-/

/-- Total margin of a partial allocation and price vector at ratio ρ. -/
noncomputable def total_bundle_margin {M N : Type} [Fintype M] [DecidableEq M] [Fintype N]
    (v : N → Finset M → ℝ) (b : N → ℝ) (ρ : ℝ)
    (A : N → Finset M) (p : M → ℝ) : ℝ :=
  ∑ i, bundle_margin (v i) (ρ * aps_share (v i) (b i)) p (A i)

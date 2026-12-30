import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleMargin
import AFTD.Kb.GameTheoryEconomics.AnypriceShare

/-!
# total_margin

Topic: fair_division   Node: d9a59a6c3219

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.2, p. 3

The total margin of a partial allocation A and price vector p at approximation ratio ρ is the sum over all agents of their bundle margins with target ρ times their AnyPrice share.
-/

/-- Total margin of a partial allocation and price vector across all agents. -/
noncomputable def total_margin {M N : Type} [Fintype M] [DecidableEq M] [Fintype N]
    (v : N → Finset M → ℝ) (b : N → ℝ) (ρ : ℝ)
    (A : N → Finset M) (p : M → ℝ) : ℝ :=
  ∑ i, bundle_margin (v i) (ρ * anyprice_share (v i) (b i)) p (A i)

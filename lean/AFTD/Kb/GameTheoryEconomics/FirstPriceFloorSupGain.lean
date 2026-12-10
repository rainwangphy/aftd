import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceFloorGain

/-!
# firstPriceFloorSupGain

Topic: mechanism_design   Node: 91340c884a9a

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:110

For valuation profile v : I → ℝ, bidder i : I, benchmark M : ℝ, and measure μ on I → ℝ, the supremum floor deviation gain firstPriceFloorSupGain v i M μ is the supremum over r in the subtype Set.Icc 0 M of the integral ∫ b, firstPriceFloorGain v i r.val b ∂μ.
-/

/-- Bidder i's supremum expected gain from floor deviations in [0, M]. -/
noncomputable def firstPriceFloorSupGain {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (i : I) (M : ℝ) (μ : MeasureTheory.Measure (I → ℝ)) : ℝ :=
  ⨆ r : Set.Icc 0 M, ∫ b, firstPriceFloorGain v i r.val b ∂μ

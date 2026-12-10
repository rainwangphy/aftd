import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AuctionMaxBid

/-!
# firstPriceRevenueShortfall

Topic: mechanism_design   Node: 92b985f09e1b

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:112

The expected revenue shortfall relative to benchmark M under joint bid distribution mu is the expected value of max(M - H(b), 0), where H(b) is the highest bid.
-/

/-- Expected revenue shortfall relative to M under bid distribution mu. -/
noncomputable def firstPriceRevenueShortfall {I : Type*} [Fintype I] [Nontrivial I]
    (M : ℝ) (μ : MeasureTheory.Measure (I → ℝ)) : ℝ :=
  ∫ b, max (M - Auction.maxBid b) 0 ∂μ

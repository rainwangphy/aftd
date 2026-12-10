import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AuctionMaxBid

/-!
# firstPriceWinProb

Topic: mechanism_design   Node: e8afcfd2c766

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:100

For a finite, nontrivial type I with decidable equality of at least two bidders, a real bid profile b : I → ℝ, and a bidder i : I, firstPriceWinProb b i is defined as 1 divided by the cardinality of {j : I | b j = Auction.maxBid b} (cast to ℝ) if b i = Auction.maxBid b, and 0 otherwise.
-/

/-- Probability that bidder i wins in a first-price auction with uniform tie breaking. -/
noncomputable def firstPriceWinProb {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (b : I → ℝ) (i : I) : ℝ :=
  if b i = Auction.maxBid b then
    1 / ((Finset.univ.filter (fun j => b j = Auction.maxBid b)).card : ℝ)
  else 0

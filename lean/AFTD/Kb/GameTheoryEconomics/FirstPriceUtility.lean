import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceWinProb

/-!
# firstPriceUtility

Topic: mechanism_design   Node: f60584401bb7

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:100

For a finite nontrivial type I with decidable equality, valuation profile v : I → ℝ, bid profile b : I → ℝ, and bidder i : I, the expected utility firstPriceUtility v b i is defined as (v i - b i) * firstPriceWinProb b i.
-/

/-- Expected utility of bidder i in a first-price auction with uniform tie breaking. -/
noncomputable def firstPriceUtility {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v b : I → ℝ) (i : I) : ℝ :=
  (v i - b i) * firstPriceWinProb b i

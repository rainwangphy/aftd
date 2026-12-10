import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceUtility

/-!
# firstPriceFloorGain

Topic: mechanism_design   Node: 95b2e5f175a8

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:135

For valuation profile v : I → ℝ, bidder i : I, floor r : ℝ, and bid profile b : I → ℝ, the payoff gain firstPriceFloorGain v i r b from deviating to floor r is firstPriceUtility v (Function.update b i (max (b i) r)) i - firstPriceUtility v b i.
-/

/-- Payoff gain of bidder i from deviating to a bid floor r. -/
noncomputable def firstPriceFloorGain {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (i : I) (r : ℝ) (b : I → ℝ) : ℝ :=
  firstPriceUtility v (Function.update b i (max (b i) r)) i - firstPriceUtility v b i

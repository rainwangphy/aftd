import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ClockAuction
import AFTD.Kb.GameTheoryEconomics.ClockAuctionWinners

/-!
# ClockAuction.socialWelfare

Topic: mechanism_design   Node: 161270a200b4

Provenance: formalization of a published result. Source: arXiv:2612.15114 Section 4

The utilitarian social welfare achieved by a clock auction tree T : ClockAuction α on valuation profile v : α → ℝ from active finite set active : Finset α, defined as the sum of v i over all winning bidders i ∈ ClockAuction.winners T v active.
-/

/-- Utilitarian social welfare obtained by a clock auction on profile v. -/
noncomputable def ClockAuction.socialWelfare {α : Type*} [DecidableEq α] (T : ClockAuction α) (v : α → ℝ) (active : Finset α) : ℝ := Finset.sum (ClockAuction.winners T v active) v

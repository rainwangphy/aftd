import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ClockAuction
import AFTD.Kb.GameTheoryEconomics.ClockAuctionWinners
import AFTD.Kb.GameTheoryEconomics.ClockAuctionValid

/-!
# clock_auction_winners_mem_of_valid

Topic: mechanism_design   Node: 31ec6c0e09d3

Provenance: helper lemma. arXiv:2612.15114 Section 4

For any type α with decidable equality, family of finite subsets F : Finset (Finset α), valuation profile v : α → ℝ, and valid clock auction tree T satisfying ClockAuction.Valid F T active curP, the terminal winner finite set ClockAuction.winners T v active belongs to F.
-/

/-- A valid deterministic clock auction terminates with a feasible set of winners. -/
theorem clock_auction_winners_mem_of_valid {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {T : ClockAuction α} {active : Finset α} {curP : α → ℝ} (h : ClockAuction.Valid F T active curP) (v : α → ℝ) : ClockAuction.winners T v active ∈ F := by
  induction h with
  | leaf active p hp => simpa [ClockAuction.winners.eq_1] using hp
  | query i p onAccept onReject active curP hi hle hacc hrej ihacc ihrej =>
      rw [ClockAuction.winners.eq_2]
      split
      · exact ihacc
      · exact ihrej

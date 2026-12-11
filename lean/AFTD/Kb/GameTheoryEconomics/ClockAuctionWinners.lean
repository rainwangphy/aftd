import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ClockAuction

/-!
# ClockAuction.winners

Topic: mechanism_design   Node: a0ad5f84d269

Provenance: formalization of a published result. Source: arXiv:2612.15114 Section 4

Given a type α with decidable equality, a clock auction tree T : ClockAuction α, a valuation function v : α → ℝ, and a finite active set active : Finset α, ClockAuction.winners T v active returns the finite set of winning bidders Finset α: at a leaf it returns active, and at a query of bidder i at price p it recurses on the accept branch with active if p ≤ v i, and on the reject branch with active.erase i if v i < p.
-/

/-- Terminal winner finset of a deterministic clock auction under valuation profile v. -/
noncomputable def ClockAuction.winners {α : Type*} [DecidableEq α] (T : ClockAuction α) (v : α → ℝ) (active : Finset α) : Finset α := match T with
  | leaf => active
  | query i p onAccept onReject =>
      if p ≤ v i then
        ClockAuction.winners onAccept v active
      else
        ClockAuction.winners onReject v (active.erase i)

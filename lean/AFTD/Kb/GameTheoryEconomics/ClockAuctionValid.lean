import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ClockAuction

/-!
# ClockAuction.Valid

Topic: mechanism_design   Node: 3cfcf812c061

Provenance: formalization of a published result. Source: arXiv:2612.15114 Section 4

Given a type α with decidable equality and a family of finite subsets F : Finset (Finset α), the inductive predicate ClockAuction.Valid F relates a clock auction tree T : ClockAuction α, an active finite set active : Finset α, and a current price function curP : α → ℝ: a leaf is valid if active ∈ F, and a query node for bidder i at price p with accept branch onAccept and reject branch onReject is valid if i ∈ active, curP i ≤ p, onAccept is valid for active and price function Function.update curP i p, and onReject is valid for active.erase i and curP.
-/

/-- Validity predicate for a deterministic clock auction under feasibility constraints. -/
inductive ClockAuction.Valid {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : ClockAuction α → Finset α → (α → ℝ) → Prop | leaf (active : Finset α) (p : α → ℝ) (hF : active ∈ F) :
      ClockAuction.Valid F leaf active p
  | query (i : α) (p : ℝ) (onAccept onReject : ClockAuction α)
      (active : Finset α) (curP : α → ℝ)
      (hi : i ∈ active) (hp : curP i ≤ p)
      (hAccept : ClockAuction.Valid F onAccept active (Function.update curP i p))
      (hReject : ClockAuction.Valid F onReject (active.erase i) curP) :
      ClockAuction.Valid F (query i p onAccept onReject) active curP

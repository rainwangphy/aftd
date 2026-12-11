import AFTD.Prelude

/-!
# ClockAuction

Topic: mechanism_design   Node: 656392b95c0a

Provenance: formalization of a published result. Source: arXiv:2612.15114 Section 4

A deterministic clock auction on bidder type α is an interactive decision tree whose internal nodes make price queries to bidders and whose leaves terminate the auction.
-/

/-- Deterministic clock auction modeled as an interactive tree of price offers. -/
inductive ClockAuction (α : Type*) | leaf : ClockAuction α
  | query (i : α) (p : ℝ) (onAccept : ClockAuction α) (onReject : ClockAuction α) : ClockAuction α

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_seller_realized_welfare

Topic: mechanism_design   Node: 72b3e9c8d0dd

Provenance: formalization of a published result. Source: arXiv:2612.03036:326

The realized social welfare for a finite seller distribution S, buyer valuation v, and buyer offer o, equal to the expected seller cost if the buyer stays out, and equal to the expected value (v if cost c j ≤ p, otherwise c j) if the buyer offers price p.
-/

/-- Realized social welfare for an offer against a finite seller distribution. -/
noncomputable def finite_seller_realized_welfare {κ : Type*} [Fintype κ] (S : FiniteSellerDist κ) (v : ℝ) (o : Option ℝ) : ℝ := match o with
  | none => ∑ j, S.f j * S.c j
  | some p => ∑ j, S.f j * (if S.c j ≤ p then v else S.c j)

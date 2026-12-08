import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerProfit
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_seller_is_best_response

Topic: mechanism_design   Node: 2cf6d8eb4c7f

Provenance: formalization of a published result. Source: arXiv:2612.03036:335

For a finite seller distribution S, reserve price r, and buyer valuation v, an offer o is a best response if it is allowed under reserve r (r ≤ p when o = some p) and achieves profit at least as high as any other allowed offer.
-/

/-- Best-response condition for a buyer under reserve r. -/
def finite_seller_is_best_response {κ : Type*} [Fintype κ] (S : FiniteSellerDist κ) (r : ℝ) (v : ℝ) (o : Option ℝ) : Prop := (match o with | none => True | some p => r ≤ p) ∧
  ∀ o' : Option ℝ, (match o' with | none => True | some p => r ≤ p) →
    finite_buyer_profit S v o' ≤ finite_buyer_profit S v o

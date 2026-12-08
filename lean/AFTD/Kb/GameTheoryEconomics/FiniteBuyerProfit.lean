import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteSellerCdf
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_buyer_profit

Topic: mechanism_design   Node: e8baf7f02d85

Provenance: formalization of a published result. Source: arXiv:2612.03036:335

The expected profit of a buyer with valuation v offering o against a finite seller distribution S, equal to 0 if the buyer stays out (none) and (v - p) * finite_seller_cdf S p if offering price p (some p).
-/

/-- Expected profit of a buyer offering o against seller distribution S. -/
noncomputable def finite_buyer_profit {κ : Type*} [Fintype κ] (S : FiniteSellerDist κ) (v : ℝ) (o : Option ℝ) : ℝ := match o with
  | none => 0
  | some p => (v - p) * finite_seller_cdf S p

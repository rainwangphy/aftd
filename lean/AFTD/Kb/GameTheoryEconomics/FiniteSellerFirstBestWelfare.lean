import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_seller_first_best_welfare

Topic: mechanism_design   Node: d7bb0f02df00

Provenance: formalization of a published result. Source: arXiv:2612.03036:328

The first-best expected social welfare for seller distribution S and buyer distribution G, equal to the expected maximum of buyer valuation and seller cost.
-/

/-- First-best social welfare for a finite seller and finite buyer distribution. -/
noncomputable def finite_seller_first_best_welfare {κ ι : Type*} [Fintype κ] [Fintype ι]
    (S : FiniteSellerDist κ) (G : FiniteBuyerDist ι) : ℝ := ∑ i, G.w i * ∑ j, S.f j * max (G.v i) (S.c j)

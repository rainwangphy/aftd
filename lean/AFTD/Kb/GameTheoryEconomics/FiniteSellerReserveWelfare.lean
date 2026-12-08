import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist
import AFTD.Kb.GameTheoryEconomics.FiniteSellerRealizedWelfare
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_seller_reserve_welfare

Topic: mechanism_design   Node: db1a593d9b82

Provenance: formalization of a published result. Source: arXiv:2612.03036:340

The expected social welfare of buyer-offering under a strategy profile strat mapping buyer types in G to offers against seller distribution S.
-/

/-- Expected social welfare of buyer-offering under a strategy profile. -/
noncomputable def finite_seller_reserve_welfare {κ ι : Type*} [Fintype κ] [Fintype ι]
    (S : FiniteSellerDist κ) (G : FiniteBuyerDist ι) (strat : ι → Option ℝ) : ℝ := ∑ i, G.w i * finite_seller_realized_welfare S (G.v i) (strat i)

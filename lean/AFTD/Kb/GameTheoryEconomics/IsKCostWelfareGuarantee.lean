import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteSellerReserveWelfare
import AFTD.Kb.GameTheoryEconomics.FiniteSellerFirstBestWelfare
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist
import AFTD.Kb.GameTheoryEconomics.FiniteSellerIsBestResponse
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# is_k_cost_welfare_guarantee

Topic: mechanism_design   Node: d21dc1fe2cfa

Provenance: formalization of a published result. Source: arXiv:2612.03036:349

A real number ρ is the exact welfare guarantee of buyer-offering with a reserve against k-cost sellers if: (1) for every k-cost seller S and every finite buyer distribution G, there exists a reserve r ≥ 0 such that every best-response profile achieves expected welfare at least ρ times the first-best welfare; and (2) for every ε > 0, there exists a k-cost seller and a finite buyer distribution on which every reserve admits a best-response profile achieving expected welfare at most ρ + ε times the first-best welfare.
-/

/-- Exact welfare guarantee ratio of buyer-offering against k-cost sellers. -/
def is_k_cost_welfare_guarantee (k : ℕ) (ρ : ℝ) : Prop := (∀ (S : FiniteSellerDist (Fin k)) {ι : Type} [Fintype ι] (G : FiniteBuyerDist ι),
    ∃ r ≥ 0, ∀ strat : ι → Option ℝ,
      (∀ i, finite_seller_is_best_response S r (G.v i) (strat i)) →
      ρ * finite_seller_first_best_welfare S G ≤ finite_seller_reserve_welfare S G strat) ∧
  (∀ ε > 0, ∃ (S : FiniteSellerDist (Fin k)) (m : ℕ) (G : FiniteBuyerDist (Fin m)),
    ∀ r ≥ 0, ∃ strat : Fin m → Option ℝ,
      (∀ i, finite_seller_is_best_response S r (G.v i) (strat i)) ∧
      finite_seller_reserve_welfare S G strat ≤ (ρ + ε) * finite_seller_first_best_welfare S G)

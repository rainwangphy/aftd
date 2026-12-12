import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finset_dominates

Topic: combinatorics   Node: caf45cc4f0d7

Provenance: formalization of a published result. Source: arXiv:2612.17085 Section 2

Given a linearly ordered type α, an explicit natural number r, and two finite sets u and v of α, finset_dominates r u v is defined as the proposition that there exist proofs hu : u.card = r and hv : v.card = r such that for all i : Fin r, Finset.orderEmbOfFin v hv i ≤ Finset.orderEmbOfFin u hu i.
-/

/-- Componentwise dominance on r-element finsets in a linearly ordered type. -/
def finset_dominates {α : Type*} [LinearOrder α] (r : ℕ) (u v : Finset α) : Prop := ∃ (hu : u.card = r) (hv : v.card = r),
    ∀ i : Fin r, Finset.orderEmbOfFin v hv i ≤ Finset.orderEmbOfFin u hu i

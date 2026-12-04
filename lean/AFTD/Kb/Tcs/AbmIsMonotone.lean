import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# abm_is_monotone

Topic: combinatorics   Node: 63097f8d5b13

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 2

A Boolean function f : (Fin n → Bool) → Bool on the Boolean hypercube Fin n → Bool is monotone (abm_is_monotone f) if it is order-preserving (Monotone f) with respect to the pointwise partial order.
-/

/-- A Boolean function f : (Fin n → Bool) → Bool is monotone if it is order-preserving. -/
def abm_is_monotone {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := Monotone f

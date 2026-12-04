import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# abm_max_false

Topic: combinatorics   Node: b036bc4d6f3e

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 2

The set abm_max_false f of maximal false points of a Boolean function f : (Fin n → Bool) → Bool consists of all x : Fin n → Bool such that f x = false and for every y > x under the pointwise order, f y = true.
-/

/-- The set maxF(f) of maximal false points of a Boolean function f : (Fin n → Bool) → Bool. -/
def abm_max_false {n : ℕ} (f : (Fin n → Bool) → Bool) : Set (Fin n → Bool) := {x | f x = false ∧ ∀ y > x, f y = true}

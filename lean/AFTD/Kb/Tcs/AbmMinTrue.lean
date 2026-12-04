import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# abm_min_true

Topic: combinatorics   Node: f6380bf1b7ba

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 2

The set abm_min_true f of minimal true points of a Boolean function f : (Fin n → Bool) → Bool consists of all x : Fin n → Bool such that f x = true and for every y < x under the pointwise order, f y = false.
-/

/-- The set minT(f) of minimal true points of a Boolean function f : (Fin n → Bool) → Bool. -/
def abm_min_true {n : ℕ} (f : (Fin n → Bool) → Bool) : Set (Fin n → Bool) := {x | f x = true ∧ ∀ y < x, f y = false}

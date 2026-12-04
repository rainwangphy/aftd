import AFTD.Prelude
import AFTD.Kb.Tcs.AbmMinTrue
import AFTD.Kb.Tcs.AbmMaxFalse

/-!
# abm_boundary

Topic: combinatorics   Node: ae5c987f18f6

Provenance: formalization of a published result. Source: arXiv:2612.03877 Definition 2.1

The boundary abm_boundary f of a Boolean function f : (Fin n → Bool) → Bool is the union of abm_min_true f and abm_max_false f.
-/

/-- The boundary of a Boolean function f : (Fin n → Bool) → Bool is the union of its minimal true and maximal false points. -/
def abm_boundary {n : ℕ} (f : (Fin n → Bool) → Bool) : Set (Fin n → Bool) := abm_min_true f ∪ abm_max_false f

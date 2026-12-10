import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingCompletionTime

/-!
# airplane_refueling_sum

Topic: np_completeness   Node: 44a34ff82ec9

Provenance: formalization of a published result. Source: arXiv:2612.10978 Eq. (1)

For an implicit natural number {n : ℕ}, positive integer processing times c : Fin n → ℕ+, positive integer weights v : Fin n → ℕ+, and a permutation π : Equiv.Perm (Fin n), airplane_refueling_sum c v π is the sum over all jobs j : Fin n of (v j : ℚ) / airplane_refueling_completion_time c π j.
-/

/-- Weighted reciprocal completion time objective for airplane refueling. -/
def airplane_refueling_sum {n : ℕ} (c : Fin n → ℕ+) (v : Fin n → ℕ+) (π : Equiv.Perm (Fin n)) : ℚ := ∑ j : Fin n, (v j : ℚ) / airplane_refueling_completion_time c π j

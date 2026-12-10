import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingSum

/-!
# airplane_refueling_decision

Topic: np_completeness   Node: d250525f5ea9

Provenance: formalization of a published result. Source: arXiv:2612.10978 Sec. 2

For an implicit natural number {n : ℕ}, positive integer processing times c : Fin n → ℕ+, positive integer weights v : Fin n → ℕ+, and a rational threshold θ : ℚ, airplane_refueling_decision c v θ asserts that there exists a permutation π : Equiv.Perm (Fin n) such that θ ≤ airplane_refueling_sum c v π.
-/

/-- Decision problem for airplane refueling with threshold θ. -/
def airplane_refueling_decision {n : ℕ} (c : Fin n → ℕ+) (v : Fin n → ℕ+) (θ : ℚ) : Prop := ∃ π : Equiv.Perm (Fin n), θ ≤ airplane_refueling_sum c v π

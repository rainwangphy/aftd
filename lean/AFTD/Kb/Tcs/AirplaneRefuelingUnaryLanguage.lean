import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingUnaryEncode
import AFTD.Kb.Tcs.AirplaneRefuelingDecision

/-!
# airplane_refueling_unary_language

Topic: np_completeness   Node: 377ca209b8e0

Provenance: formalization of a published result. Source: arXiv:2612.10978 Sec. 5

The unary airplane refueling language airplane_refueling_unary_language is the set of Bool words w such that there exist n : ℕ, c : Fin n → ℕ+, v : Fin n → ℕ+, and θ : ℚ with w = airplane_refueling_unary_encode n c v θ and airplane_refueling_decision c v θ.
-/

/-- Unary language for the airplane refueling decision problem. -/
def airplane_refueling_unary_language : Language Bool := { w : List Bool | ∃ (n : ℕ) (c : Fin n → ℕ+) (v : Fin n → ℕ+) (θ : ℚ),
      w = airplane_refueling_unary_encode n c v θ ∧ airplane_refueling_decision c v θ }

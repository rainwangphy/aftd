import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionLosingIff
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy

/-!
# three_move_subtraction_forward_propagation

Topic: combinatorial_games   Node: 876f3ae8072d

Provenance: formalization of a published result. Source: arXiv:2612.36820 Theorem 3.1

Let S = {x, y, z} be a three-element subtraction set with 1 ≤ x < y < z under normal play, and let P = {n ∈ ℕ | subtraction_grundy {x, y, z} n = 0} be the set of losing positions. For every t ∈ P, exactly one of t + y + z - x and t + y + z belongs to P.
-/

/-- Forward propagation of losing positions in three-move subtraction games: exactly one of t + y + z - x and t + y + z is losing. -/
theorem three_move_subtraction_forward_propagation
    (x y z : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    let P : Set ℕ := {n | subtraction_grundy {x, y, z} n = 0}
    ∀ (t : ℕ) (_ : t ∈ P),
      (t + y + z - x ∈ P ∧ t + y + z ∉ P) ∨
      (t + y + z - x ∉ P ∧ t + y + z ∈ P) := by
  intro P t ht
  have h := three_move_subtraction_losing_iff x y z hx hxy hyz t ht
  tauto

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionMinSetOfDiffInterEqZero
import AFTD.Kb.GameTheoryEconomics.SubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_is_minimum_subtraction_set

Topic: combinatorial_games   Node: 5b5e73b906f6

Provenance: formalization of a published result. Source: arXiv:2612.03786 Theorem 1.3 -- Extremal elements of the family of subtraction sets with common P-positions in subtraction games

Let n be a natural number, S ⊆ (Fin n → ℕ) a subtraction set avoiding 0, and W = P_positions S. If the intersection of the subtraction difference subtraction_diff S ((subtraction_diff W W)ᶜ) with W equals {0}, then for every subtraction set S₁ in subtraction_game_family W, S is a subset of S₁.
-/

/-- Sufficient condition for a subtraction set S to be minimum under inclusion in the family of subtraction sets with P-positions W. -/
theorem subtraction_is_minimum_subtraction_set {n : ℕ}
    (S : Set (Fin n → ℕ)) (hS : ∀ s ∈ S, s ≠ 0)
    (W : Set (Fin n → ℕ)) (hW : P_positions S = W)
    (h_inter : subtraction_diff S ((subtraction_diff W W)ᶜ) ∩ W = {0}) :
    ∀ S₁ ∈ subtraction_game_family W, S ⊆ S₁ :=
  (subtraction_min_set_of_diff_inter_eq_zero S hS W hW h_inter).2

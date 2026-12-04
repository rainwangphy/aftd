import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.SubtractionMaxSetPrescribedPPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_game_family_mem_max

Topic: combinatorial_games   Node: ce8a59ee5634

Provenance: formalization of a published result. Source: arXiv:2612.03786, Theorem 1.1

For any dimension n and any set of positions W ⊆ Fin n → ℕ, if the family of subtraction sets subtraction_game_family W is nonempty, then the maximum candidate M = (subtraction_diff W W)ᶜ belongs to subtraction_game_family W.
-/

/-- If the family of subtraction sets for W is nonempty, then the complement of the subtraction difference of W with itself belongs to the family. -/
theorem subtraction_game_family_mem_max {n : ℕ} (W : Set (Fin n → ℕ))
    (hW : ∃ S, S ∈ subtraction_game_family W) :
    (subtraction_diff W W)ᶜ ∈ subtraction_game_family W := by
  obtain ⟨h1, h2, -⟩ := subtraction_max_set_prescribed_p_positions W hW
  exact ⟨h1, h2⟩

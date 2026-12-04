import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDual
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositions

/-!
# zero_not_mem_subtraction_dual

Topic: combinatorial_games   Node: f22e17bf9efa

Provenance: helper lemma. arXiv:2612.03458 Definition 3.1

For any subset S ⊆ (Fin n → ℕ), the zero position 0 does not belong to subtraction_dual S.
-/

/-- The zero position 0 does not belong to the dual subtraction set S*. -/
theorem zero_not_mem_subtraction_dual {n : ℕ} (S : Set (Fin n → ℕ)) :
    (0 : Fin n → ℕ) ∉ subtraction_dual S := by
  intro h
  exact h.2 rfl

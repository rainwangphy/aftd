import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff

/-!
# zero_mem_subtraction_diff

Topic: combinatorial_games   Node: b98744f1a880

Provenance: helper lemma. arXiv:2612.03786, Section 2

For any subset W of Fin n → ℕ containing the zero position 0, the zero position 0 belongs to the subtraction set subtraction_diff W W.
-/

/-- The zero position belongs to subtraction_diff W W whenever 0 ∈ W. -/
theorem zero_mem_subtraction_diff {n : ℕ} {W : Set (Fin n → ℕ)} (h : (0 : Fin n → ℕ) ∈ W) :
    (0 : Fin n → ℕ) ∈ subtraction_diff W W := by
  simp only [subtraction_diff]
  exact ⟨0, h, 0, h, by simp⟩

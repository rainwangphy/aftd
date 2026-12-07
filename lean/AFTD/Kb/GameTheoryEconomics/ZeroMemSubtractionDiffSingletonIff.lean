import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.ZeroMemSubtractionDiff

/-!
# zero_mem_subtraction_diff_singleton_iff

Topic: combinatorial_games   Node: 2ac00d29ff6e

Provenance: helper lemma. arXiv:2612.03786 proof of Theorem 1.3

For any natural number n, position s : Fin n → ℕ, and subset S₁ of Fin n → ℕ, the zero position 0 belongs to the subtraction difference subtraction_diff {s} S₁ if and only if s belongs to S₁.
-/

/-- The zero position belongs to the subtraction difference of a singleton {s} and S₁ if and only if s ∈ S₁. -/
theorem zero_mem_subtraction_diff_singleton_iff {n : ℕ} (s : Fin n → ℕ) (S₁ : Set (Fin n → ℕ)) :
    (0 : Fin n → ℕ) ∈ subtraction_diff {s} S₁ ↔ s ∈ S₁ := by first | exact zero_mem_subtraction_diff | (apply zero_mem_subtraction_diff <;> assumption) | (apply zero_mem_subtraction_diff <;> simp_all) | simpa using zero_mem_subtraction_diff | (simp only [subtraction_diff] at *; first | exact zero_mem_subtraction_diff | (apply zero_mem_subtraction_diff <;> assumption) | (apply zero_mem_subtraction_diff <;> simp_all) | simpa using zero_mem_subtraction_diff)

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.SubtractionMaxSetPrescribedPPositions
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# zero_mem_diff_inter_p_positions

Topic: combinatorial_games   Node: 34684388eada

Provenance: helper lemma. arXiv:2612.03786, Lemma in Proof of Theorem 3.1

For any natural number n, any subtraction set S ⊆ (Fin n → ℕ) avoiding 0 with P_positions S = W, and any move vector s ∈ S, the zero position 0 belongs to the intersection of subtraction_diff S ((subtraction_diff W W)ᶜ) with W.
-/

/-- The zero position belongs to (S - M) ∩ W whenever S is a nonempty subtraction set with P-positions W. -/
theorem zero_mem_diff_inter_p_positions {n : ℕ}
    (S : Set (Fin n → ℕ)) (hS_ne : ∀ s ∈ S, s ≠ 0)
    (W : Set (Fin n → ℕ)) (hW : P_positions S = W)
    (s : Fin n → ℕ) (hs : s ∈ S) :
    (0 : Fin n → ℕ) ∈ subtraction_diff S ((subtraction_diff W W)ᶜ) ∩ W := by
  obtain ⟨-, -, hsub⟩ := subtraction_max_set_prescribed_p_positions W ⟨S, hS_ne, hW⟩
  have hsM : s ∈ (subtraction_diff W W)ᶜ := hsub S hS_ne hW hs
  refine ⟨?_, ?_⟩
  · exact ⟨s, hs, s, hsM, by simp⟩
  · rw [← hW]
    exact zero_mem_P_positions S

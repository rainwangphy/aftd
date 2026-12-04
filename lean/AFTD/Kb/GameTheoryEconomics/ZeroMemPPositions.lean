import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# zero_mem_P_positions

Topic: combinatorial_games   Node: e249c1dc92d0

Provenance: helper lemma. arXiv:2612.03786 section 1

The zero position is a P-position for any subtraction set S on Fin n → ℕ.
-/

/-- The zero position is always a P-position in a normal-play subtraction game. -/
theorem zero_mem_P_positions {n : ℕ} (S : Set (Fin n → ℕ)) :
    (0 : Fin n → ℕ) ∈ P_positions S := by
  unfold P_positions
  simp only [Set.mem_ofPred_eq]
  rw [WellFounded.fix_eq]
  intro y s _ hs_ne h
  exfalso
  apply hs_ne
  ext i
  have hi := congr_fun h i
  simp only [Pi.zero_apply, Pi.add_apply] at hi
  simp only [Pi.zero_apply]
  omega

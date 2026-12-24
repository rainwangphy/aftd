import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingStep

/-!
# doubling_step_right_even

Topic: combinatorial_games   Node: ecb976f9bf06

Provenance: helper lemma. arXiv:2612.34504, Invariant 2 proof

Let k be a natural number, d : Fin k → ℕ a function, and i, j : Fin k distinct indices with i ≠ j. Then doubling_step d i j j is even.
-/

/-- The target field j of a doubling move always receives an even number of tokens 2 * d_j. -/
lemma doubling_step_right_even {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) : Even (doubling_step d i j j) := by
  simp [doubling_step, hij.symm]

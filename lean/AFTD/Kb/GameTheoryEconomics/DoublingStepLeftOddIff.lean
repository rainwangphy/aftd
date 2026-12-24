import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingStep

/-!
# doubling_step_left_odd_iff

Topic: combinatorial_games   Node: 60aa87c17f58

Provenance: helper lemma. arXiv:2612.34504, Invariant 2 proof

Let k be a natural number, d : Fin k → ℕ a function, and i, j : Fin k indices with d j ≤ d i. Then doubling_step d i j i is odd if and only if (Odd (d i) ↔ Even (d j)).
-/

/-- The source field i is odd after a doubling move iff exactly one of d_i and d_j was odd. -/
lemma doubling_step_left_odd_iff {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (hle : d j ≤ d i) : Odd (doubling_step d i j i) ↔ (Odd (d i) ↔ Even (d j)) := by
  simp [doubling_step, Nat.odd_sub hle]

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingKOdd

/-!
# doubling_k_odd_all_even

Topic: combinatorial_games   Node: fbd75a46497d

Provenance: helper lemma. arXiv:2612.34504, Section 1.2

If every field in a distribution d has an even count, then doubling_k_odd d is zero.
-/

/-- If every field in a distribution is even, the odd field count is zero. -/
lemma doubling_k_odd_all_even {k : ℕ} (d : Fin k → ℕ) (h : ∀ m, Even (d m)) : doubling_k_odd d = 0 := by
  simp [doubling_k_odd, h]

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingKOdd

/-!
# doubling_k_odd_all_odd

Topic: combinatorial_games   Node: 2d3af2dfe12b

Provenance: helper lemma. arXiv:2612.34504, Section 1.2

If every field in a distribution d of length k has an odd count, then doubling_k_odd d equals k.
-/

/-- If every field in a distribution is odd, the odd field count is k. -/
lemma doubling_k_odd_all_odd {k : ℕ} (d : Fin k → ℕ) (h : ∀ m, Odd (d m)) : doubling_k_odd d = k := by
  unfold doubling_k_odd
  rw [Finset.filter_true_of_mem (fun m _ => h m)]
  simp

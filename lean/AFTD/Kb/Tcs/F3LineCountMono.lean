import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount

/-!
# f3_line_count_mono

Topic: combinatorics   Node: 87a78979beef

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

Adding points to a finite ternary set does not decrease its number of lines.
-/

theorem f3_line_count_mono {n : ℕ} {S T : Finset (Fin n → ZMod 3)}
    (h : S ⊆ T) : f3_line_count S ≤ f3_line_count T := by
  unfold f3_line_count
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powersetCard_mono h))

import AFTD.Prelude

/-!
# move_optimality_ratio_le

Topic: fair_division   Node: ed5b97d8041f

Provenance: helper lemma. arXiv:2612.02868 Lemma 3.2

For any real numbers x and y, if (1 + x) * (1 - y) ≤ 1, then x ≤ y * (1 + x).
-/

/-- Algebraic rearrangement for the move-optimality ratio condition. -/
lemma move_optimality_ratio_le (x y : ℝ)
    (h : (1 + x) * (1 - y) ≤ 1) :
    x ≤ y * (1 + x) := by
  linarith [show (1 + x) * (1 - y) = 1 + x - y * (1 + x) by ring]

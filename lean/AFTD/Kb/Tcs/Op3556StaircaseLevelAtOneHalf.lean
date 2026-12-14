import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK

/-!
# op3556_staircase_level_at_one_half

Topic: approximation   Node: e568539068d0

Provenance: helper lemma. arXiv:2611.30731; Open Problem OP-3556

At variance parameter q = 1/2, the staircase level wsept_staircase_L_k 2 (1/2) equals 3, and the candidate ratio 1 + 1 / (2 * (1/2) * 3) equals 4/3.
-/

/-- Staircase level and ratio for the base case k=2 at q=1/2. -/
theorem op3556_staircase_level_at_one_half :
    wsept_staircase_L_k 2 (1 / 2) = 3 ∧
    1 + 1 / (2 * (1 / 2 : ℝ) * 3) = 4 / 3 := by
  norm_num [wsept_staircase_L_k]

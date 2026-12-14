import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK

/-!
# op3556_staircase_level_crossover_at_one_fifteenth

Topic: approximation   Node: 70681b8ad39a

Provenance: helper lemma. arXiv:2611.30731; Open Problem OP-3556

At variance parameter q = 1/15, the staircase levels wsept_staircase_L_k 2 (1/15) and wsept_staircase_L_k 3 (1/15) both equal 5, and the candidate ratio 1 + 1 / (2 * (1/15) * 5) equals 5/2.
-/

/-- Staircase level crossover tie between k=2 and k=3 at q=1/15. -/
theorem op3556_staircase_level_crossover_at_one_fifteenth :
    wsept_staircase_L_k 2 (1 / 15) = 5 ∧
    wsept_staircase_L_k 3 (1 / 15) = 5 ∧
    1 + 1 / (2 * (1 / 15 : ℝ) * 5) = 5 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wsept_staircase_L_k
    norm_num
  · unfold wsept_staircase_L_k
    norm_num
  · norm_num

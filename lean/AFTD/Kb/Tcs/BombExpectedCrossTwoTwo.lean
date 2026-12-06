import AFTD.Prelude
import AFTD.Kb.Tcs.BombExpectedCross

/-!
# bomb_expected_cross_two_two

Topic: online_algorithms   Node: 95dc7fd175fd

Provenance: formalization of a published result. Source: knowledgebase (OP-3083)

The expected number of cross-hub matches in random-decision-order greedy matching on the bomb graph with 2 hubs on each side equals 13/12.
-/

/-- The expected number of cross-hub matches on the bomb graph with 2 hubs per side is 13/12. -/
theorem bomb_expected_cross_two_two : bomb_expected_cross 2 2 = 13 / 12 := by
  simp only [bomb_expected_cross.eq_3, bomb_expected_cross.eq_1, bomb_expected_cross.eq_2]
  norm_num

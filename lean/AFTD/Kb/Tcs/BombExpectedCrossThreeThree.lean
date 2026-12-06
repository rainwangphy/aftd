import AFTD.Prelude
import AFTD.Kb.Tcs.BombExpectedCross

/-!
# bomb_expected_cross_three_three

Topic: online_algorithms   Node: b0f4707c43df

Provenance: formalization of a published result. Source: knowledgebase (OP-3083)

The expected number of cross-hub matches in random-decision-order greedy matching on the bomb graph with 3 hubs on each side equals 407/240.
-/

/-- The expected number of cross-hub matches on the bomb graph with 3 hubs per side is 407/240. -/
theorem bomb_expected_cross_three_three : bomb_expected_cross 3 3 = 407 / 240 := by
  simp only [bomb_expected_cross.eq_3, bomb_expected_cross.eq_1, bomb_expected_cross.eq_2]
  norm_num

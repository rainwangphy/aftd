import AFTD.Prelude
import AFTD.Kb.Tcs.BombExpectedCross
import AFTD.Kb.Tcs.BombExpectedCrossTwoTwo

/-!
# bomb_expected_cross_one_one

Topic: online_algorithms   Node: 74979b420e99

Provenance: formalization of a published result. Source: knowledgebase (OP-3083)

The recurrence function bomb_expected_cross evaluated at (1, 1) equals 1/2.
-/

/-- The recurrence function bomb_expected_cross evaluated at (1, 1) equals 1/2. -/
theorem bomb_expected_cross_one_one : bomb_expected_cross 1 1 = 1 / 2 := by first | exact bomb_expected_cross_two_two | (apply bomb_expected_cross_two_two <;> assumption) | (apply bomb_expected_cross_two_two <;> simp_all) | simpa using bomb_expected_cross_two_two | (simp only [bomb_expected_cross] at *; first | exact bomb_expected_cross_two_two | (apply bomb_expected_cross_two_two <;> assumption) | (apply bomb_expected_cross_two_two <;> simp_all) | simpa using bomb_expected_cross_two_two)

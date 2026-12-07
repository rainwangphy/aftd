import AFTD.Prelude
import AFTD.Kb.Tcs.RectangleTileable
import AFTD.Kb.Tcs.NotRectangleTileableTwoThreeOfOddOfNotThreeDvd

/-!
# not_rectangle_tileable_two_three_five_five

Topic: combinatorics   Node: adff63bf3830

Provenance: helper lemma. arXiv:2612.02855 Section 2.3

A 5 by 5 square cannot be tiled by squares of side lengths belonging to {2, 3}.
-/

/-- A 5 by 5 square cannot be tiled by squares of side lengths 2 and 3. -/
theorem not_rectangle_tileable_two_three_five_five :
    ¬ rectangle_tileable {2, 3} 5 5 := not_rectangle_tileable_two_three_of_odd_of_not_three_dvd 5 5 (by decide) (by decide)

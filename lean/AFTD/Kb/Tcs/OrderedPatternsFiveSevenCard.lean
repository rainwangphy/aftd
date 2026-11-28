import AFTD.Prelude
import AFTD.Kb.Tcs.OrderedPatterns
import AFTD.Kb.Tcs.BoxPattern

/-!
# ordered_patterns_five_seven_card

Topic: combinatorics   Node: a29a2265ce49

Provenance: helper lemma. step towards grid_box_free_max_five_seven

The $5\times 7$ grid has exactly $2\binom52\binom72 = 420$ ordered coloured rectangle slots.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- There are 420 coloured rectangle slots in the $5\times 7$ grid. -/
theorem ordered_patterns_five_seven_card : (ordered_patterns 5 7).card = 420 := by decide

import AFTD.Prelude
import AFTD.Kb.Tcs.Grid57PrefixObstruction
import AFTD.Kb.Tcs.Grid57PairCost

/-!
# grid57_fixed1_prefix_group2

Topic: combinatorics   Node: 3e7f34cb1a8b

Provenance: helper lemma. OP-1867: sorted-column finite obstruction computed in experiments 43999 and 44004–44005; related work arXiv:2611.19635 section 6.

The fixed column 1 and any sorted next column in the indicated eight-value range cannot extend to seven columns with pair cost at most nine.
-/

set_option maxHeartbeats 4000000
set_option linter.all false

theorem grid57_fixed1_prefix_group2 (a : Fin 32) (hlo : 16 ≤ a.val) (hhi : a.val < 24) : grid57_prefix_obstruction 1 a := by
  fin_cases a <;> try norm_num at hlo <;> try norm_num at hhi <;> unfold grid57_prefix_obstruction <;> decide

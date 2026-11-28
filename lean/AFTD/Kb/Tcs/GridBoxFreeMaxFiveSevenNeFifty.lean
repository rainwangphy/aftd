import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFreeMax
import AFTD.Kb.Tcs.GridBoxFreeMaxFiveSevenEqFiftyTwo

/-!
# grid_box_free_max_five_seven_ne_fifty

Topic: combinatorics   Node: 1ee71bb884a4

Provenance: original. Related work: arXiv:2611.19635, sections 5 and 6. OP-1867. Experiments 44354 and 44355 construct and independently check the order-three orbit packing.

The conjectured equality N(5,7) = 50 is false.
-/

theorem grid_box_free_max_five_seven_ne_fifty : grid_box_free_max 5 7 ≠ 50 := by
  rw [grid_box_free_max_five_seven_eq_fifty_two]
  decide

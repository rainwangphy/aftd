import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorCPrimeEqSmallestPartTableSum

/-!
# two_color_table_value_3_13_241_parts_five_seven

Topic: combinatorics   Node: 4edaf6153608

Provenance: helper lemma. Helper for not_signed_positivity_two_color_partitions (negation of OP-3286's main statement; thread RT-5).

Kernel evaluation of the smallest-part table values tc_T2 3 13 241 s (terms of C'(3, 13, 241)) for the listed odd s.
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tc_eval_3_13_241_helper_2 : tc_T2 3 13 241 5 = 105 ∧ tc_T2 3 13 241 7 = -1809 := by decide +kernel

theorem two_color_table_value_3_13_241_parts_five_seven : tc_T2 3 13 241 5 = 105 ∧ tc_T2 3 13 241 7 = -1809 := by
  exact tc_eval_3_13_241_helper_2

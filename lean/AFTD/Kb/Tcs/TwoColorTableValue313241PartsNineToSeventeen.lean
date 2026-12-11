import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorCPrimeEqSmallestPartTableSum

/-!
# two_color_table_value_3_13_241_parts_nine_to_seventeen

Topic: combinatorics   Node: 4a5150053096

Provenance: helper lemma. Helper for not_signed_positivity_two_color_partitions (negation of OP-3286's main statement; thread RT-5).

Kernel evaluation of the smallest-part table values tc_T2 3 13 241 s (terms of C'(3, 13, 241)) for the listed odd s.
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tc_eval_3_13_241_helper_3 : tc_T2 3 13 241 9 = -3408 ∧ tc_T2 3 13 241 11 = -1173 ∧ tc_T2 3 13 241 13 = 142 ∧ tc_T2 3 13 241 15 = 26 ∧ tc_T2 3 13 241 17 = -1 := by decide +kernel

theorem two_color_table_value_3_13_241_parts_nine_to_seventeen : tc_T2 3 13 241 9 = -3408 ∧ tc_T2 3 13 241 11 = -1173 ∧ tc_T2 3 13 241 13 = 142 ∧ tc_T2 3 13 241 15 = 26 ∧ tc_T2 3 13 241 17 = -1 := by
  exact tc_eval_3_13_241_helper_3

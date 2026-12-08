import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions0415
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions1623
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions2427
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions2831
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions3239
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions4047
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions4855
import AFTD.Kb.Tcs.Op1056OneLiftChecksDimensions5662
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_all_dimensions

Topic: combinatorics   Node: eb07518dc87b

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Combine the checked dimension intervals.

For each natural number represented by a Fin 63 index and at least four, the specified exhaustive finite one-lift coverage computation succeeds.
-/

open WCPLiftCoverage

theorem op1056_one_lift_all_dimensions (n : Fin 63) (low : 4 ≤ n.val) : dimension n.val=true := by
  have upper := n.isLt
  by_cases h4 : n.val ≤ 15
  · exact op1056_one_lift_checks_dimensions_04_15 n.val (by omega) h4
  by_cases h16 : n.val ≤ 23
  · exact op1056_one_lift_checks_dimensions_16_23 n.val (by omega) h16
  by_cases h24 : n.val ≤ 27
  · exact op1056_one_lift_checks_dimensions_24_27 n.val (by omega) h24
  by_cases h28 : n.val ≤ 31
  · exact op1056_one_lift_checks_dimensions_28_31 n.val (by omega) h28
  by_cases h32 : n.val ≤ 39
  · exact op1056_one_lift_checks_dimensions_32_39 n.val (by omega) h32
  by_cases h40 : n.val ≤ 47
  · exact op1056_one_lift_checks_dimensions_40_47 n.val (by omega) h40
  by_cases h48 : n.val ≤ 55
  · exact op1056_one_lift_checks_dimensions_48_55 n.val (by omega) h48
  exact op1056_one_lift_checks_dimensions_56_62 n.val (by omega) (by omega)

import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_04_15

Topic: combinatorics   Node: 09b335d327af

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 4 to 15 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_04 : dimension 4=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_05 : dimension 5=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_06 : dimension 6=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_07 : dimension 7=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_08 : dimension 8=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_09 : dimension 9=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_10 : dimension 10=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_11 : dimension 11=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_12 : dimension 12=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_13 : dimension 13=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_14 : dimension 14=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_15 : dimension 15=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_04_15 (n : ℕ) (low : 4 ≤ n) (high : n ≤ 15) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_04
  · exact WCPLiftCoverage.checked_dim_05
  · exact WCPLiftCoverage.checked_dim_06
  · exact WCPLiftCoverage.checked_dim_07
  · exact WCPLiftCoverage.checked_dim_08
  · exact WCPLiftCoverage.checked_dim_09
  · exact WCPLiftCoverage.checked_dim_10
  · exact WCPLiftCoverage.checked_dim_11
  · exact WCPLiftCoverage.checked_dim_12
  · exact WCPLiftCoverage.checked_dim_13
  · exact WCPLiftCoverage.checked_dim_14
  · exact WCPLiftCoverage.checked_dim_15

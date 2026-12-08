import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_48_55

Topic: combinatorics   Node: b912eb957116

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 48 to 55 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_48 : dimension 48=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_49 : dimension 49=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_50 : dimension 50=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_51 : dimension 51=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_52 : dimension 52=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_53 : dimension 53=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_54 : dimension 54=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_55 : dimension 55=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_48_55 (n : ℕ) (low : 48 ≤ n) (high : n ≤ 55) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_48
  · exact WCPLiftCoverage.checked_dim_49
  · exact WCPLiftCoverage.checked_dim_50
  · exact WCPLiftCoverage.checked_dim_51
  · exact WCPLiftCoverage.checked_dim_52
  · exact WCPLiftCoverage.checked_dim_53
  · exact WCPLiftCoverage.checked_dim_54
  · exact WCPLiftCoverage.checked_dim_55

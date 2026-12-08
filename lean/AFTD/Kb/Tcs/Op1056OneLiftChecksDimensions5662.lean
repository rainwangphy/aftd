import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_56_62

Topic: combinatorics   Node: 9d5a54d56d63

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 56 to 62 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_56 : dimension 56=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_57 : dimension 57=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_58 : dimension 58=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_59 : dimension 59=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_60 : dimension 60=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_61 : dimension 61=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_62 : dimension 62=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_56_62 (n : ℕ) (low : 56 ≤ n) (high : n ≤ 62) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_56
  · exact WCPLiftCoverage.checked_dim_57
  · exact WCPLiftCoverage.checked_dim_58
  · exact WCPLiftCoverage.checked_dim_59
  · exact WCPLiftCoverage.checked_dim_60
  · exact WCPLiftCoverage.checked_dim_61
  · exact WCPLiftCoverage.checked_dim_62

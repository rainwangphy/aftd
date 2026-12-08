import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_40_47

Topic: combinatorics   Node: 968f43e9b772

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 40 to 47 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_40 : dimension 40=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_41 : dimension 41=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_42 : dimension 42=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_43 : dimension 43=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_44 : dimension 44=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_45 : dimension 45=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_46 : dimension 46=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_47 : dimension 47=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_40_47 (n : ℕ) (low : 40 ≤ n) (high : n ≤ 47) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_40
  · exact WCPLiftCoverage.checked_dim_41
  · exact WCPLiftCoverage.checked_dim_42
  · exact WCPLiftCoverage.checked_dim_43
  · exact WCPLiftCoverage.checked_dim_44
  · exact WCPLiftCoverage.checked_dim_45
  · exact WCPLiftCoverage.checked_dim_46
  · exact WCPLiftCoverage.checked_dim_47

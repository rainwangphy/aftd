import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_32_39

Topic: combinatorics   Node: 75ed831e00fb

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 32 to 39 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_32 : dimension 32=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_33 : dimension 33=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_34 : dimension 34=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_35 : dimension 35=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_36 : dimension 36=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_37 : dimension 37=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_38 : dimension 38=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_39 : dimension 39=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_32_39 (n : ℕ) (low : 32 ≤ n) (high : n ≤ 39) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_32
  · exact WCPLiftCoverage.checked_dim_33
  · exact WCPLiftCoverage.checked_dim_34
  · exact WCPLiftCoverage.checked_dim_35
  · exact WCPLiftCoverage.checked_dim_36
  · exact WCPLiftCoverage.checked_dim_37
  · exact WCPLiftCoverage.checked_dim_38
  · exact WCPLiftCoverage.checked_dim_39

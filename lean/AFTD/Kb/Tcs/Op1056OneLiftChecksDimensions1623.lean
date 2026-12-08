import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_16_23

Topic: combinatorics   Node: 6553243ab40f

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 16 to 23 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_16 : dimension 16=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_17 : dimension 17=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_18 : dimension 18=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_19 : dimension 19=true := by decide +kernel

end WCPLiftCoverage

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_20 : dimension 20=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_21 : dimension 21=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_22 : dimension 22=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_23 : dimension 23=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_16_23 (n : ℕ) (low : 16 ≤ n) (high : n ≤ 23) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_16
  · exact WCPLiftCoverage.checked_dim_17
  · exact WCPLiftCoverage.checked_dim_18
  · exact WCPLiftCoverage.checked_dim_19
  · exact WCPLiftCoverage.checked_dim_20
  · exact WCPLiftCoverage.checked_dim_21
  · exact WCPLiftCoverage.checked_dim_22
  · exact WCPLiftCoverage.checked_dim_23

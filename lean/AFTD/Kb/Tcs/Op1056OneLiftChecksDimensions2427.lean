import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_24_27

Topic: combinatorics   Node: b4d103ddbb54

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 24 to 27 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_24 : dimension 24=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_25 : dimension 25=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_26 : dimension 26=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_27 : dimension 27=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_24_27 (n : ℕ) (low : 24 ≤ n) (high : n ≤ 27) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_24
  · exact WCPLiftCoverage.checked_dim_25
  · exact WCPLiftCoverage.checked_dim_26
  · exact WCPLiftCoverage.checked_dim_27

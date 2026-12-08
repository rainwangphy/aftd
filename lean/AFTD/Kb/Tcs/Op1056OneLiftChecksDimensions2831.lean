import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates

/-!
# op1056_one_lift_checks_dimensions_28_31

Topic: combinatorics   Node: f9609ab3115a

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Evaluate the dimension-specific budget recursion by kernel reduction and cover the integer interval.

For every integer information dimension n from 28 to 31 inclusive, the specified finite exhaustive cyclic-code coverage test evaluates to true.
-/

namespace WCPLiftCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_28 : dimension 28=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_29 : dimension 29=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_30 : dimension 30=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem checked_dim_31 : dimension 31=true := by decide +kernel

end WCPLiftCoverage

open WCPLiftCoverage

theorem op1056_one_lift_checks_dimensions_28_31 (n : ℕ) (low : 28 ≤ n) (high : n ≤ 31) : dimension n=true := by
  interval_cases n
  · exact WCPLiftCoverage.checked_dim_28
  · exact WCPLiftCoverage.checked_dim_29
  · exact WCPLiftCoverage.checked_dim_30
  · exact WCPLiftCoverage.checked_dim_31

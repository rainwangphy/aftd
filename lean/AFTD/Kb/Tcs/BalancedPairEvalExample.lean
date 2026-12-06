import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedPair

/-!
# balanced_pair_eval_example

Topic: combinatorics   Node: 2120642f57bd

Provenance: helper lemma. arXiv:2612.00469 Section 3, Table 2

The balanced-pair convexity minimum bp(41, 3) equals 260.
-/

/-- Sanity check: bp(41, 3) = 260 as computed in arXiv:2612.00469. -/
theorem balanced_pair_eval_example : balanced_pair 41 3 = 260 := by decide

import AFTD.Prelude
import AFTD.Kb.Tcs.DilateExpectedMinFract
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# dilate_expected_min_fract_empty

Topic: combinatorics   Node: 389733fcb0e9

Provenance: helper lemma. folklore

The expected minimum fractional part in a random dilate of the empty set is zero.
-/

/-- The expected minimum fractional part of the empty set is 0. -/
theorem dilate_expected_min_fract_empty : dilate_expected_min_fract ∅ = 0 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [dilate_expected_min_fract] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)

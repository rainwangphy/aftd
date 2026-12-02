import AFTD.Prelude
import AFTD.Kb.Tcs.IsTwoColorRadoNumber
import AFTD.Kb.Tcs.QuadraticRisingFactorialEq
import AFTD.Kb.Tcs.QuadraticRisingFactorialTwoColorForcedTwentyOne
import AFTD.Kb.Tcs.TwoColorForced

/-!
# quadratic_rising_factorial_rado_two_ne_twenty_five

Topic: combinatorics   Node: f95e30b89991

Provenance: formalization of a published result. Source: arXiv:2611.40205 Section 5.6

The proposition is_two_color_rado_number quadratic_rising_factorial_eq 25 does not hold; that is, 25 is not the two-color Rado number for quadratic_rising_factorial_eq.
-/

/-- Refutation of R_2(x - y = z(z + 1)) = 25: the exact two-color Rado number is not 25. -/
theorem quadratic_rising_factorial_rado_two_ne_twenty_five :
    ¬ is_two_color_rado_number quadratic_rising_factorial_eq 25 := by
  intro h
  exact (h.2 21 (by norm_num)) quadratic_rising_factorial_two_color_forced_twenty_one

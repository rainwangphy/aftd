import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionPower
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergSevenBlock9
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_seven_power_bound

Topic: combinatorics   Node: e161fb42705e

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

For every r ≥ 7 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 8a+8 with r colors and tolerance t is at least (11a+12+t)r.
-/

set_option maxHeartbeats 3900000

/-- For every r ≥ 7 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 8a+8 with r colors and tolerance t is at least (11a+12+t)r. -/
theorem alternating_tverberg_seven_power_bound {r : ℕ} (hr : 7 ≤ r) (a t : ℕ) :
    (11*a+12+t)*r ≤ alternating_tverberg_number (a*8+8) r t := by
  have H : alternating_tverberg_insertion_witness 8 7 83 :=
    alternating_tverberg_polynomial_site (by decide) (by decide) (by decide)
      alternating_tverberg_seven_block_9
  have U := alternating_tverberg_insertion_power (m := 77) (by decide) (by decide)
    (by decide) H a
  have bad := alternating_tverberg_failure_of_insertion (by decide) U t
  have pad := alternating_tverberg_padding_failure (by omega) (by decide) hr bad
  rw [show (a*77+83+7*t)/7+1=11*a+12+t by omega] at pad
  by_contra! low
  apply pad
  apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
    (show 2 ≤ r by omega) t)
  rw [Nat.mul_sub]
  omega

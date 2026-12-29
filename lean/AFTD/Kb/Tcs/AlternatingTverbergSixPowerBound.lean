import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionPower
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock7
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_six_power_bound

Topic: combinatorics   Node: 000b3af48cf8

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

For every r ≥ 6 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 6a+6 with r colors and tolerance t is at least (8a+9+t)r.
-/

set_option maxHeartbeats 3900000

/-- For every r ≥ 6 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 6a+6 with r colors and tolerance t is at least (8a+9+t)r. -/
theorem alternating_tverberg_six_power_bound {r : ℕ} (hr : 6 ≤ r) (a t : ℕ) :
    (8*a+9+t)*r ≤ alternating_tverberg_number (a*6+6) r t := by
  have H : alternating_tverberg_insertion_witness 6 6 53 :=
    alternating_tverberg_polynomial_site (by decide) (by decide) (by decide)
      alternating_tverberg_six_block_7
  have U := alternating_tverberg_insertion_power (m := 48) (by decide) (by decide)
    (by decide) H a
  have bad := alternating_tverberg_failure_of_insertion (by decide) U t
  have pad := alternating_tverberg_padding_failure (by omega) (by decide) hr bad
  rw [show (a*48+53+6*t)/6+1=8*a+9+t by omega] at pad
  by_contra! low
  apply pad
  apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
    (show 2 ≤ r by omega) t)
  rw [Nat.mul_sub]
  omega

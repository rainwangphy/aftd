import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionPower
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergFiveBase
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_five_power_bound

Topic: combinatorics   Node: 7c5ce28a7a6a

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

For every r ≥ 5 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 4a+4 with r colors and tolerance t is at least (5a+6+t)r.
-/

set_option maxHeartbeats 3900000

/-- For every r ≥ 5 and nonnegative integers a and t, the alternating Tverberg threshold in dimension 4a+4 with r colors and tolerance t is at least (5a+6+t)r. -/
theorem alternating_tverberg_five_power_bound {r : ℕ} (hr : 5 ≤ r) (a t : ℕ) :
    (5*a+6+t)*r ≤ alternating_tverberg_number (a*4+4) r t := by
  have H : alternating_tverberg_insertion_witness 4 5 29 :=
    alternating_tverberg_polynomial_site (by decide) (by decide) (by decide)
      alternating_tverberg_five_base
  have U := alternating_tverberg_insertion_power (m := 25) (by decide) (by decide)
    (by decide) H a
  have bad := alternating_tverberg_failure_of_insertion (by decide) U t
  have pad := alternating_tverberg_padding_failure (by omega) (by decide) hr bad
  rw [show (a*25+29+5*t)/5+1=5*a+6+t by omega] at pad
  by_contra! low
  apply pad
  apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
    (show 2 ≤ r by omega) t)
  rw [Nat.mul_sub]
  omega

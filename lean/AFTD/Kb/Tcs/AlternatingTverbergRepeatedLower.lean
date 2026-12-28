import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFiveRepeat
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock

/-!
# alternating_tverberg_repeated_lower

Topic: combinatorics   Node: cdc0ecdabcaf

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Compare the upper bound (1) in the paper.

For every r ≥ 5, every d with d+1=5a+b for nonnegative integers a,b, and every tolerance t, writing N=29a+4b+5t, the alternating threshold is strictly greater than N+(⌊N/5⌋+1)(r−5).
-/

set_option maxHeartbeats 1600000

/-- For every r ≥ 5, every d with d+1=5a+b for nonnegative integers a,b, and every tolerance t, writing N=29a+4b+5t, the alternating threshold is strictly greater than N+(⌊N/5⌋+1)(r−5). -/
theorem alternating_tverberg_repeated_lower {d r a b : ℕ} (hr : 5 ≤ r)
    (h : 5*a+b=d+1) (t : ℕ) :
    29*a+4*b+5*t+((29*a+4*b+5*t)/5+1)*(r-5) < alternating_tverberg_number d r t := by
  have H := alternating_tverberg_five_repeat a b
  rw [h] at H
  have hn : d+1 ≤ 29*a+4*b := by omega
  have bad := alternating_tverberg_failure_of_insertion (by decide : 2 ≤ 5)
    (alternating_tverberg_polynomial_site (by decide : 2 ≤ 5) hn le_rfl H) t
  have bad' := alternating_tverberg_padding_failure (d := d) (n := 29*a+4*b+5*t)
    (by omega) (by decide : 2 ≤ 5) hr bad
  exact lt_of_not_ge fun hle => bad' (alternating_tverberg_tolerant_mono _ _ _ _ _ hle
    (alternating_tverberg_threshold_mem (by omega) t))

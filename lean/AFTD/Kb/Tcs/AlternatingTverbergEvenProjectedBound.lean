import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSevenCompatibleBlocks
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_even_projected_bound

Topic: combinatorics   Node: 83b58cf960ff

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1 and Theorem 4. Common profile construction in state/campaigns/op_4489_tolerance_additivity/chambers.md with lift-2.json through lift-18.json checked in experiment 91890.

For every h ≥ 1, r ≥ 7 and t ≥ 0, the alternating threshold in dimension 2h is at least (⌊26h/9⌋+1+t)r.
-/

set_option maxHeartbeats 2000000

/-- For every h ≥ 1, r ≥ 7 and t ≥ 0, the alternating threshold in dimension 2h is at least (⌊26h/9⌋+1+t)r. -/
theorem alternating_tverberg_even_projected_bound {r : ℕ} (hr : 7 ≤ r)
    (h : ℕ) (hh : 1 ≤ h) (t : ℕ) :
    (26*h/9+1+t)*r ≤ alternating_tverberg_number (2*h) r t := by
  have site := alternating_tverberg_seven_compatible_blocks h hh
  have bad := alternating_tverberg_failure_of_insertion (by decide) site t
  have pad := alternating_tverberg_padding_failure (by omega) (by decide) hr bad
  rw [show (7*(26*h/9)+6+7*t)/7+1=26*h/9+1+t by omega] at pad
  by_contra! low
  apply pad
  apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
    (show 2 ≤ r by omega) t)
  rw [Nat.mul_sub]
  omega

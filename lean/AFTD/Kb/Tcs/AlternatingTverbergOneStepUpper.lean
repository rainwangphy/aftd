import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantShiftOne
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_one_step_upper

Topic: combinatorics   Node: 8fa735260bff

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2 increasing tolerance by one raises the alternating threshold by at most r.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2 increasing tolerance by one raises the alternating threshold by at most r. -/
theorem alternating_tverberg_one_step_upper {d r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    alternating_tverberg_number d r (t+1) ≤ alternating_tverberg_number d r t + r := by
  exact Nat.sInf_le (s := { n | alternating_tverberg_tolerant d r (t+1) n })
    (alternating_tverberg_tolerant_shift_one hr (alternating_tverberg_threshold_mem hr t))

import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergOneStepUpper
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMany
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergExtendLong
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_eventual_increment

Topic: combinatorics   Node: 90ecd11ad694

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. The paper gives a general upper bound in (1) and a sufficient moment-curve insertion criterion in (3).

For any natural numbers d ≥ 1, r ≥ 2 and t > r⌈d/2⌉, the alternating Tverberg numbers satisfy c_{t+1}(d,r) = c_t(d,r) + r.
-/

set_option maxHeartbeats 1200000

/-- For any natural numbers d ≥ 1, r ≥ 2 and t > r⌈d/2⌉, the alternating Tverberg numbers satisfy c_{t+1}(d,r) = c_t(d,r) + r. -/
theorem alternating_tverberg_eventual_increment {d r t : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (ht : r*((d+1)/2) < t) :
    alternating_tverberg_number d r (t+1) = alternating_tverberg_number d r t + r := by
  refine le_antisymm (alternating_tverberg_one_step_upper hr t) ?_
  let c := alternating_tverberg_number d r (t+1)
  have hc : alternating_tverberg_tolerant d r (t+1) c := alternating_tverberg_threshold_mem hr _
  have hc' := alternating_tverberg_tolerant_many hr hc
  rw [Nat.succ_mul] at hc'
  have hd' : d+1 ≤ c-r := by
    have h1 := Nat.mul_le_mul_right ((d+1)/2) hr
    have h2 := Nat.mul_le_mul_left t hr
    omega
  have hold : alternating_tverberg_tolerant d r t (c-r) := by
    by_contra bad
    apply alternating_tverberg_extend_long (m := t) hr hd' (by omega) (by omega) bad
    rwa [Nat.sub_add_cancel (by omega : r ≤ c)]
  have hl : alternating_tverberg_number d r t ≤ c-r :=
    Nat.sInf_le (s := { n | alternating_tverberg_tolerant d r t n }) hold
  change alternating_tverberg_number d r t + r ≤ c
  omega

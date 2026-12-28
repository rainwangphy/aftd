import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionOfFailure
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMany
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_insertion_iff

Topic: combinatorics   Node: 2f726655ea08

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. The paper gives a general upper bound in (1) and a sufficient moment-curve insertion criterion in (3).

For any natural numbers d ≥ 1 and r ≥ 2, the equality c_t(d,r) = c_0(d,r)+rt for every natural t is equivalent to the existence of an alternating Tverberg insertion witness in dimension d for r classes and length c_0(d,r)−1.
-/

set_option maxHeartbeats 1200000

/-- For any natural numbers d ≥ 1 and r ≥ 2, the equality c_t(d,r) = c_0(d,r)+rt for every natural t is equivalent to the existence of an alternating Tverberg insertion witness in dimension d for r classes and length c_0(d,r)−1. -/
theorem alternating_tverberg_insertion_iff {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ t : ℕ, alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t) ↔
      alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1) := by
  let n := alternating_tverberg_number d r 0 - 1
  have hn : alternating_tverberg_number d r 0 = n+1 := by
    have := alternating_tverberg_tolerant_many hr (alternating_tverberg_threshold_mem (d := d) hr 0)
    unfold n
    omega
  constructor
  · intro h
    let T := r*((d+1)/2)+1
    apply alternating_tverberg_insertion_of_failure (t := T) hr (Nat.lt_succ_self _)
    intro ht
    have hle : alternating_tverberg_number d r T ≤ n+r*T :=
      Nat.sInf_le (s := {k | alternating_tverberg_tolerant d r T k}) ht
    rw [h T,hn] at hle
    omega
  · intro hw t
    apply le_antisymm (alternating_tverberg_tolerance_upper_bound d r hd hr t)
    have hlt : n+r*t < alternating_tverberg_number d r t := by
      by_contra! hl
      exact alternating_tverberg_failure_of_insertion hr hw t
        (alternating_tverberg_tolerant_mono d r t _ _ hl (alternating_tverberg_threshold_mem hr t))
    omega

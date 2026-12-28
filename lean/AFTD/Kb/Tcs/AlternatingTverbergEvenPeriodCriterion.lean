import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenStepBound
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
# alternating_tverberg_even_period_criterion

Topic: combinatorics   Node: b81213772102

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For even d ≥ 1 and r ≥ 2, additivity at every tolerance is equivalent to the following condition on complete rounds. For every q ≥ 0, if the zero-tolerance guarantee fails on rq points, an insertion witness exists at length rq.
-/

set_option maxHeartbeats 1600000

/-- For even d ≥ 1 and r ≥ 2, additivity at every tolerance is equivalent to the following condition on complete rounds. For every q ≥ 0, if the zero-tolerance guarantee fails on rq points, an insertion witness exists at length rq. -/
theorem alternating_tverberg_even_period_criterion {d r : ℕ} (hd : Even d)
    (hd' : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ t : ℕ, alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t) ↔
      ∀ q : ℕ, ¬ alternating_tverberg_tolerant d r 0 (r*q) →
        alternating_tverberg_insertion_witness d r (r*q) := by
  let M := alternating_tverberg_number d r 0
  have hpos : 0 < M := by
    have h := alternating_tverberg_tolerant_many hr (alternating_tverberg_threshold_mem (d := d) hr 0)
    simpa [M] using h
  constructor
  · intro h q bad
    let T := r*((d+1)/2)+1
    have hq : r*q < M := lt_of_not_ge fun hle =>
      bad (alternating_tverberg_tolerant_mono d r 0 M _ hle (alternating_tverberg_threshold_mem hr _))
    apply alternating_tverberg_insertion_of_failure (t := T) hr (Nat.lt_succ_self _)
    intro ht
    have hle : alternating_tverberg_number d r T ≤ r*q+r*T :=
      Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r T n}) ht
    rw [h T] at hle
    exact hq.not_ge (Nat.le_of_add_le_add_right hle)
  · intro sites t
    let q := (M-1)/r
    have hq : r*q < M := (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt hpos (by decide))
    have hup : M ≤ r*q + r := by
      have hx : (M-1)%r + r*q = M-1 := Nat.mod_add_div _ _
      have hy := Nat.mod_lt (M-1) (show 0 < r by omega)
      omega
    have bad : ¬ alternating_tverberg_tolerant d r 0 (r*q) :=
      fun h => hq.not_ge (Nat.sInf_le (s := {k | alternating_tverberg_tolerant d r 0 k}) h)
    refine le_antisymm (alternating_tverberg_tolerance_upper_bound d r hd' hr t) ?_
    have he : r*q + r*(t+1) = r*q+r+r*t := by ring
    have hbad := alternating_tverberg_failure_of_insertion hr (sites q bad) (t+1)
    have hlt : r*q+r+r*t < alternating_tverberg_number d r (t+1) := by
      rw [← he]
      exact lt_of_not_ge fun hle => hbad
        (alternating_tverberg_tolerant_mono d r (t+1) _ _ hle (alternating_tverberg_threshold_mem hr _))
    have hu := hlt.trans_le (alternating_tverberg_even_step_bound hd hr t)
    rw [Nat.mul_succ, Nat.add_right_comm (r*q) r (r*t), ← Nat.mul_add] at hu
    have hq' : q + t < alternating_tverberg_number d r t / r :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hu)
    have hlo := (Nat.mul_le_mul_left r hq').trans
      (Nat.mul_div_le (alternating_tverberg_number d r t) r)
    rw [Nat.mul_succ, Nat.mul_add] at hlo
    change M + r*t ≤ _
    omega

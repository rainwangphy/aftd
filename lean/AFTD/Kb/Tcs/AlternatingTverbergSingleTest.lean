import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergOneStepUpper
import AFTD.Kb.Tcs.AlternatingTverbergEventualIncrement
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_single_test

Topic: combinatorics   Node: cf2637156eb2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For fixed d ≥ 1 and r ≥ 2 the formula c_t(d,r) = c_0(d,r)+rt holds for all natural t if and only if it holds for t = r⌈d/2⌉+1.
-/

set_option maxHeartbeats 1200000

/-- For fixed d ≥ 1 and r ≥ 2 the formula c_t(d,r) = c_0(d,r)+rt holds for all natural t if and only if it holds for t = r⌈d/2⌉+1. -/
theorem alternating_tverberg_single_test {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ t : ℕ, alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t) ↔
      alternating_tverberg_number d r (r*((d+1)/2)+1) =
        alternating_tverberg_number d r 0 + r*(r*((d+1)/2)+1) := by
  let T := r*((d+1)/2)+1
  let c := alternating_tverberg_number d r
  constructor
  · exact fun h => h _
  intro h t
  change c T = c 0 + r*T at h
  change c t = c 0 + r*t
  rcases le_total t T with ht|ht
  · suffices ∀ u, u ≤ T → c u = c 0 + r*u from this t ht
    intro u hu
    induction hu using Nat.decreasingInduction with
    | self => exact h
    | of_succ u _ ih =>
      have hu : c (u+1) ≤ c u + r := alternating_tverberg_one_step_upper hr u
      have hu' : c u ≤ c 0 + r*u := alternating_tverberg_tolerance_upper_bound d r hd hr u
      rw [Nat.mul_succ] at ih
      omega
  · induction t, ht using Nat.le_induction with
    | base => exact h
    | succ t hle ih =>
      have hu : c (t+1) = c t + r := alternating_tverberg_eventual_increment hd hr hle
      rw [hu, ih, Nat.mul_succ, Nat.add_assoc]

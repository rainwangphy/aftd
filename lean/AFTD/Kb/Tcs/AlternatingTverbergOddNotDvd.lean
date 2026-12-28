import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergOddExtension
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_odd_not_dvd

Topic: combinatorics   Node: bab4d50e5297

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Motivated by the formulas of Theorems 1 and 3.

In every odd dimension and for every tolerance t, the threshold for an alternating partition into r ≥ 2 colors is not divisible by r.
-/

set_option maxHeartbeats 2800000

/-- In every odd dimension and for every tolerance t, the threshold for an alternating partition into r ≥ 2 colors is not divisible by r. -/
theorem alternating_tverberg_odd_not_dvd {d r : ℕ} (hd : Odd d) (hr : 2 ≤ r) (t : ℕ) :
    ¬ r ∣ alternating_tverberg_number d r t := by
  let n := alternating_tverberg_number d r t - 1
  have gt : d+1+r*t < alternating_tverberg_number d r t := by
    have hbad := alternating_tverberg_failure_of_insertion hr
      (alternating_tverberg_simplex_site (d:=d) (n:=d+1) hr (Nat.le_mul_of_pos_right _ (by omega))) t
    exact lt_of_not_ge (fun h => hbad (alternating_tverberg_tolerant_mono d r t _ _ h
      (alternating_tverberg_threshold_mem hr _)))
  have eq : n+1 = alternating_tverberg_number d r t := by unfold n; omega
  intro dvd
  exact alternating_tverberg_odd_extension hd (show d+1 ≤ n by omega) hr (eq.symm ▸ dvd)
    (fun ht => by
      have := Nat.sInf_le (s := {j | alternating_tverberg_tolerant d r t j}) ht
      change alternating_tverberg_number d r t ≤ n at this
      omega) (eq.symm ▸ alternating_tverberg_threshold_mem hr t)

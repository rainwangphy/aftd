import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenStepBound
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_even_step_dvd

Topic: combinatorics   Node: 3dbc72b0d887

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For even d and r ≥ 2, an exact increase of r from tolerance t to t+1 requires that r divide the threshold at t.
-/

set_option maxHeartbeats 1600000

/-- For even d and r ≥ 2, an exact increase of r from tolerance t to t+1 requires that r divide the threshold at t. -/
theorem alternating_tverberg_even_step_dvd {d r t : ℕ} (hd : Even d) (hr : 2 ≤ r)
    (h : alternating_tverberg_number d r (t+1) = alternating_tverberg_number d r t + r) :
    r ∣ alternating_tverberg_number d r t := by
  have ht := alternating_tverberg_even_step_bound hd hr t
  rw [h, Nat.mul_succ] at ht
  refine ⟨alternating_tverberg_number d r t / r, ?_⟩
  have := Nat.mod_add_div (alternating_tverberg_number d r t) r
  omega

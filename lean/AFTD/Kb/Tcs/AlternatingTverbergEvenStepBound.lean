import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenWrap
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_even_step_bound

Topic: combinatorics   Node: 4ec535d8618d

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Compare the upper bound (1) in the paper.

For even d and r ≥ 2, the alternating threshold at tolerance t+1 is at most the least multiple of r strictly larger than the threshold at tolerance t, for all t ≥ 0.
-/

set_option maxHeartbeats 1600000

/-- For even d and r ≥ 2, the alternating threshold at tolerance t+1 is at most the least multiple of r strictly larger than the threshold at tolerance t, for all t ≥ 0. -/
theorem alternating_tverberg_even_step_bound {d r : ℕ} (hd : Even d) (hr : 2 ≤ r)
    (t : ℕ) :
    alternating_tverberg_number d r (t+1) ≤
      r * (alternating_tverberg_number d r t / r + 1) := by
  let M := alternating_tverberg_number d r t
  have hl : M < r * (M/r+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div M r
    have := Nat.mod_lt M (show 0 < r by omega)
    omega
  have h : alternating_tverberg_tolerant d r t (r * (M/r+1) - 1) :=
    alternating_tverberg_tolerant_mono d r t M _ (by omega) (alternating_tverberg_threshold_mem hr _)
  have he : r * (M/r+1) - 1 + 1 = r * (M/r+1) := by omega
  have h' := alternating_tverberg_even_wrap hd hr (by rw [he]; exact dvd_mul_right _ _) h
  rw [he] at h'
  exact Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r (t+1) n}) h'

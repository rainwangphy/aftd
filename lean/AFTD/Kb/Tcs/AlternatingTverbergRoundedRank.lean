import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankStep
import AFTD.Kb.Tcs.AlternatingTverbergEvenStepBound
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_rounded_rank

Topic: combinatorics   Node: a3143c350383

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Let d+1 be even. Whenever c₀(d,r)−1 > rs for r ≥ 2, in dimension d+1 the threshold at every tolerance t is at least r(s+2+t).
-/

set_option maxHeartbeats 3000000

/-- Let d+1 be even. Whenever c₀(d,r)−1 > rs for r ≥ 2, in dimension d+1 the threshold at every tolerance t is at least r(s+2+t). -/
theorem alternating_tverberg_rounded_rank {r d : ℕ} (hr : 2 ≤ r) (hd : Even (d+1))
    (t s : ℕ) (hs : r*s < alternating_tverberg_number d r 0 - 1) :
    r*(s+2+t) ≤ alternating_tverberg_number (d+1) r t := by
  have h := alternating_tverberg_rank_step hr d (t+1)
  have hu := alternating_tverberg_even_step_bound hd hr t
  let N := alternating_tverberg_number (d+1) r t
  have hq : s+2+t ≤ N/r := by
    by_contra! hbad
    have hle := Nat.mul_le_mul_left r (show N/r + 1 ≤ s+2+t by omega)
    change alternating_tverberg_number (d+1) r (t+1) ≤ r*(N/r+1) at hu
    rw [Nat.mul_succ] at h
    rw [Nat.mul_add r (s+2) t,Nat.mul_add r s 2] at hle
    omega
  rw [Nat.mul_comm r (s+2+t)]
  exact (Nat.le_div_iff_mul_le (by omega : 0<r)).mp hq

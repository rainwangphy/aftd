import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankJoin
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_rank_step

Topic: combinatorics   Node: a465fac9df71

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2, a one-dimensional increase from d to d+1 along with tolerance t gives a threshold of at least c₀(d,r)+r−1+rt.
-/

set_option maxHeartbeats 3000000

/-- For r ≥ 2, a one-dimensional increase from d to d+1 along with tolerance t gives a threshold of at least c₀(d,r)+r−1+rt. -/
theorem alternating_tverberg_rank_step {r : ℕ} (hr : 2 ≤ r) (d t : ℕ) :
    alternating_tverberg_number d r 0 + (r-1) + r*t ≤
      alternating_tverberg_number (d+1) r t := by
  have h := alternating_tverberg_rank_join hr d 0 0 t
  rw [Nat.zero_add,Nat.add_zero d] at h
  have bad := alternating_tverberg_failure_of_insertion hr
    (alternating_tverberg_simplex_site (d:=0) (n:=r-1) hr (by simp)) t
  have h0 : r-1+r*t < alternating_tverberg_number 0 r t := lt_of_not_ge (fun hle => bad
    (alternating_tverberg_tolerant_mono _ _ _ _ _ hle (alternating_tverberg_threshold_mem hr _)))
  omega

import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFrameIff
import AFTD.Kb.Tcs.AlternatingTverbergJoinFrame
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergFrame
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_rank_join

Topic: combinatorics   Node: 66857cbaad73

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2 the last failing length cₜ(d,r)−1 is superadditive in the pair (d+1,t). The threshold in dimension d+e+1 with tolerance t+w is at least cₜ(d,r)+c_w(e,r)−1.
-/

set_option maxHeartbeats 3000000

/-- For r ≥ 2 the last failing length cₜ(d,r)−1 is superadditive in the pair (d+1,t). The threshold in dimension d+e+1 with tolerance t+w is at least cₜ(d,r)+c_w(e,r)−1. -/
theorem alternating_tverberg_rank_join {r : ℕ} (hr : 2 ≤ r) (d e t w : ℕ) :
    alternating_tverberg_number d r t + alternating_tverberg_number e r w ≤
      alternating_tverberg_number (d+e+1) r (t+w) + 1 := by
  have block (a b : ℕ) : a+1 < alternating_tverberg_number a r b ∧
      alternating_tverberg_frame r (a+1) b (alternating_tverberg_number a r b - 1) := by
    let n := alternating_tverberg_number a r b
    have bad := alternating_tverberg_failure_of_insertion hr
      (alternating_tverberg_simplex_site (d:=a) (n:=a+1) hr (Nat.le_mul_of_pos_right _ (by omega))) b
    have gt : a+1+r*b < n := lt_of_not_ge (fun h => bad
      (alternating_tverberg_tolerant_mono _ _ _ _ _ h (alternating_tverberg_threshold_mem hr _)))
    refine ⟨by change a+1 < n; omega,(alternating_tverberg_frame_iff hr
      (show a+1 ≤ n-1 by omega)).mpr ?_⟩
    intro h
    have : n ≤ n-1 := Nat.sInf_le (s := {i | alternating_tverberg_tolerant a r b i}) h
    omega
  obtain ⟨hd,hl⟩ := block d t
  obtain ⟨he,hr'⟩ := block e w
  have h := alternating_tverberg_join_frame hr hl hr'
  rw [show d+1+(e+1)=d+e+1+1 by omega] at h
  have bad := (alternating_tverberg_frame_iff hr
    (show d+e+1+1 ≤ (alternating_tverberg_number d r t - 1)+(alternating_tverberg_number e r w - 1)
      by omega)).mp h
  by_contra! hh
  exact bad (alternating_tverberg_tolerant_mono _ _ _ _ _ (by omega)
    (alternating_tverberg_threshold_mem hr _))

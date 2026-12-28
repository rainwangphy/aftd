import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergHellyUpper
import AFTD.Kb.Tcs.AlternatingTverbergSimplexLower
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_helly_exact

Topic: combinatorics   Node: a29d719b79b0

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Lemma 1. The paper uses a moment-curve hypothesis for the lower bound.

For any natural numbers d, m, r, t such that m = d+1 and 2 ≤ m ≤ r, writing M = c_t(d,m), the alternating Tverberg number c_t(d,r) equals M + (⌊(M−1)/m⌋+1)(r−m).
-/

set_option maxHeartbeats 1200000

/-- For any natural numbers d, m, r, t such that m = d+1 and 2 ≤ m ≤ r, writing M = c_t(d,m), the alternating Tverberg number c_t(d,r) equals M + (⌊(M−1)/m⌋+1)(r−m). -/
theorem alternating_tverberg_helly_exact {d r m : ℕ} (hd : m = d+1) (hm : 2 ≤ m)
    (hr : m ≤ r) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d m t +
      ((alternating_tverberg_number d m t - 1)/m + 1)*(r-m) := by
  let M := alternating_tverberg_number d m t
  have hM : m < M := alternating_tverberg_simplex_lower hd hm
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (s := { n | alternating_tverberg_tolerant d r t n })
      (alternating_tverberg_helly_upper hd hr (by omega : 0 < M)
        (alternating_tverberg_threshold_mem hm t))
  have bad : ¬ alternating_tverberg_tolerant d m t (M-1) := by
    intro h
    have : M ≤ M-1 := Nat.sInf_le (s := { n | alternating_tverberg_tolerant d m t n }) h
    omega
  have hfail := alternating_tverberg_padding_failure (by omega : d+1 ≤ M-1) hm hr bad
  have hr' : 2 ≤ r := hm.trans hr
  change M + ((M-1)/m + 1)*(r-m) ≤ _
  by_contra! h
  exact hfail (alternating_tverberg_tolerant_mono d r t _ _ (by omega)
    (alternating_tverberg_threshold_mem hr' t))

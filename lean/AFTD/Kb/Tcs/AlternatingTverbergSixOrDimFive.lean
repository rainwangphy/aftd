import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFiveOrFewer
import AFTD.Kb.Tcs.AlternatingTverbergHellyTransfer
import AFTD.Kb.Tcs.AlternatingTverbergSixRepeat
import AFTD.Kb.Tcs.AlternatingTverbergOfEndpointLength
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_six_or_dim_five

Topic: combinatorics   Node: aba3a39bfb95

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Compare the upper bound (1) in the paper.

For d ≥ 1 and r ≥ 2, if r ≤ 6 or d ≤ 5, then at every tolerance t the alternating threshold equals the zero-tolerance threshold plus rt.
-/

set_option maxHeartbeats 1600000

/-- For d ≥ 1 and r ≥ 2, if r ≤ 6 or d ≤ 5, then at every tolerance t the alternating threshold equals the zero-tolerance threshold plus rt. -/
theorem alternating_tverberg_six_or_dim_five {d r : ℕ} (hd : 1 ≤ d)
    (hr : 2 ≤ r) (h : r ≤ 6 ∨ d ≤ 5) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  have six : ∀ m, 2 ≤ m → m ≤ 6 →
      alternating_tverberg_number d m t = alternating_tverberg_number d m 0 + m*t := by
    intro m hm hm'
    by_cases hm5 : m ≤ 5
    · exact alternating_tverberg_five_or_fewer hd hm hm5 t
    have : m = 6 := by omega
    subst m
    by_cases hd' : d ≤ 3
    · exact alternating_tverberg_helly_transfer rfl (by omega) (by omega) t
        (alternating_tverberg_five_or_fewer hd (by omega) (by omega) t)
    obtain ⟨n,hb,hn,hden⟩ := alternating_tverberg_six_repeat (d+1) (by omega)
    exact alternating_tverberg_of_endpoint_length (m := 6*d/4+1) hd hm hn hden (by omega)
      (alternating_tverberg_polynomial_site hm hn le_rfl hb) t
  by_cases h' : r ≤ 6
  · exact six r hr h'
  exact alternating_tverberg_helly_transfer rfl (by omega) (by omega) t
    (six _ (by omega) (by omega))

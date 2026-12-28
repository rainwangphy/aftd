import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergOfSiteLength
import AFTD.Kb.Tcs.AlternatingTverbergFiveRepeat
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergFourOrFewer
import AFTD.Kb.Tcs.AlternatingTverbergHellyTransfer
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock

/-!
# alternating_tverberg_five_or_fewer

Topic: combinatorics   Node: fd96bca5a8fa

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Compare the upper bound (1) in the paper.

For every dimension d ≥ 1, every number of colors 2 ≤ r ≤ 5 and every tolerance t ≥ 0, the alternating threshold equals its value at zero tolerance plus rt.
-/

set_option maxHeartbeats 1600000

/-- For every dimension d ≥ 1, every number of colors 2 ≤ r ≤ 5 and every tolerance t ≥ 0, the alternating threshold equals its value at zero tolerance plus rt. -/
theorem alternating_tverberg_five_or_fewer {d r : ℕ} (hd : 1 ≤ d)
    (hr : 2 ≤ r) (hr' : r ≤ 5) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  by_cases h : r ≤ 4
  · exact alternating_tverberg_four_or_fewer hd hr h t
  have hr5 : r=5 := by omega
  subst r
  by_cases h' : d ≤ 3
  · exact alternating_tverberg_helly_transfer rfl (by omega) (by omega) t
      (alternating_tverberg_four_or_fewer hd (by omega) (by omega) t)
  let a := (d+1)/5
  let b := (d+1)%5
  have hz : 5*a+b=d+1 := by unfold a b; omega
  have hb : b ≤ 4 := by unfold b; omega
  have H := alternating_tverberg_five_repeat a b
  rw [hz] at H
  have hn : d+1 ≤ 29*a+4*b := by omega
  exact alternating_tverberg_of_site_length (m := 7*a+b) hd hr hn (by omega) (by omega)
    (alternating_tverberg_polynomial_site hr hn le_rfl H) t

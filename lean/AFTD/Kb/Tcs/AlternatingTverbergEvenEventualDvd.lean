import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenStepDvd
import AFTD.Kb.Tcs.AlternatingTverbergEventualIncrement
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_even_eventual_dvd

Topic: combinatorics   Node: a98490659708

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For even d ≥ 1 and r ≥ 2, every alternating threshold at tolerance t > r⌈d/2⌉ is a multiple of r.
-/

set_option maxHeartbeats 1600000

/-- For even d ≥ 1 and r ≥ 2, every alternating threshold at tolerance t > r⌈d/2⌉ is a multiple of r. -/
theorem alternating_tverberg_even_eventual_dvd {d r t : ℕ} (hd : Even d)
    (hd' : 1 ≤ d) (hr : 2 ≤ r) (ht : r*((d+1)/2) < t) :
    r ∣ alternating_tverberg_number d r t := by
  exact alternating_tverberg_even_step_dvd hd hr (alternating_tverberg_eventual_increment hd' hr ht)

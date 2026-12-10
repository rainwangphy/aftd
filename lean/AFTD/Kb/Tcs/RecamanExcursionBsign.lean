import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionD
import AFTD.Kb.Tcs.RecamanExcursionM

/-!
# recaman_excursion_bsign

Topic: combinatorics   Node: eb59b033f12a

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The sign at block offset r of one block: it is -1 for r<d, +1 for d ≤ r < 2d, +1 at r = 2d, alternates +1 then -1 in the tail 2d+1 ≤ r < 2d+1+2m, and is -1 at the final step.
-/

/-- Sign at block offset r of one block of the Recaman excursion word. -/
def recaman_excursion_bsign (K r : ℕ) : ℤ := if r < recaman_excursion_d K then -1
  else if r < 2 * recaman_excursion_d K then 1
  else if r = 2 * recaman_excursion_d K then 1
  else if r < 2 * recaman_excursion_d K + 1 + 2 * recaman_excursion_m K then
    (if (r - (2 * recaman_excursion_d K + 1)) % 2 = 0 then (1 : ℤ) else -1)
  else -1

import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionP
import AFTD.Kb.Tcs.RecamanExcursionB
import AFTD.Kb.Tcs.RecamanExcursionBsign

/-!
# recaman_excursion_sgn

Topic: combinatorics   Node: 38b6808ce166

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The step sign of the Recaman excursion word: it alternates +1 then -1 on the prefix [0,2p), and thereafter is the block sign at the offset (j-2p) mod B.
-/

/-- Step sign of the Recaman excursion word at global index j. -/
def recaman_excursion_sgn (K j : ℕ) : ℤ := if j < 2 * recaman_excursion_p K then (if j % 2 = 0 then (1 : ℤ) else -1)
  else recaman_excursion_bsign K ((j - 2 * recaman_excursion_p K) % recaman_excursion_B K)

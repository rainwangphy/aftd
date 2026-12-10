import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionP
import AFTD.Kb.Tcs.RecamanExcursionT
import AFTD.Kb.Tcs.RecamanExcursionB

/-!
# recaman_excursion_N

Topic: combinatorics   Node: 3dd04205fd5d

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The total length N = 2p + T*B of the periodic long-excursion word.
-/

/-- Total length N = 2p + T*B of the Recaman excursion word. -/
def recaman_excursion_N (K : ℕ) : ℕ := 2 * recaman_excursion_p K + recaman_excursion_T K * recaman_excursion_B K

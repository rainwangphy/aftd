import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionP

/-!
# recaman_excursion_T

Topic: combinatorics   Node: 830791383b4c

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The number of repeated blocks T = p+1 of the periodic long-excursion word.
-/

/-- Number of repeated blocks T = p+1 of the Recaman excursion word. -/
def recaman_excursion_T (K : ℕ) : ℕ := recaman_excursion_p K + 1

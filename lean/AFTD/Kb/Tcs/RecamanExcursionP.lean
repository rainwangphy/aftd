import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionM

/-!
# recaman_excursion_p

Topic: combinatorics   Node: c79c5a9863ad

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The prefix length p = 3m of the (+-)^p prefix of the periodic long-excursion word.
-/

/-- Prefix half-length p = 3*m of the Recaman excursion word. -/
def recaman_excursion_p (K : ℕ) : ℕ := 3 * recaman_excursion_m K

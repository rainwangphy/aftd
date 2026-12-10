import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionD
import AFTD.Kb.Tcs.RecamanExcursionM

/-!
# recaman_excursion_B

Topic: combinatorics   Node: d532b15f206b

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The block length B = 2d+2m+2 of one repeated block (-)^d (+)^d (+)(+-)^m (-).
-/

/-- Length B = 2d+2m+2 of one block of the Recaman excursion word. -/
def recaman_excursion_B (K : ℕ) : ℕ := 2 * recaman_excursion_d K + 2 * recaman_excursion_m K + 2

import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionSgn

/-!
# recaman_excursion_u

Topic: combinatorics   Node: 3b5a3ccda26e

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The prefix-sum walk of the Recaman excursion word: u(i) is the sum of the step signs for indices below i.
-/

/-- Prefix-sum walk value of the Recaman excursion word at index i. -/
def recaman_excursion_u (K : ℕ) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, recaman_excursion_sgn K j

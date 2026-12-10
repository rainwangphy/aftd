import AFTD.Prelude

/-!
# recaman_excursion_m

Topic: combinatorics   Node: 1fd858b047d3

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The alternating-tail length parameter m = 3K^2+8K+5 of the periodic long-excursion word.
-/

/-- Alternating-tail length m = 3K^2+8K+5 of the Recaman excursion word. -/
def recaman_excursion_m (K : ℕ) : ℕ := 3 * K ^ 2 + 8 * K + 5

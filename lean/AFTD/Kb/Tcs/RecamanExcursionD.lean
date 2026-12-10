import AFTD.Prelude

/-!
# recaman_excursion_d

Topic: combinatorics   Node: f7ef678dd7bd

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The descent-run length parameter d = 3K+4 of the periodic long-excursion word.
-/

/-- Descent-run length d = 3K+4 of the Recaman excursion word. -/
def recaman_excursion_d (K : ℕ) : ℕ := 3 * K + 4

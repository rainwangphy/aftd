import AFTD.Prelude

/-!
# two_color_necklace_complement

Topic: fair_division   Node: fdb87a6237b8

Provenance: helper lemma. step towards two_color_necklace_three_cut_antipodal_walk_sharp_linear_rate

The complementary bisection of B, obtained by exchanging the two sides bead by bead.
-/

/-- Pointwise negation of a bisection; the target of the antipodal walk in `two_color_necklace_three_cut_distance`. -/
def two_color_necklace_complement {n : ℕ} (B : Fin n → Bool) : Fin n → Bool := fun i => ! B i

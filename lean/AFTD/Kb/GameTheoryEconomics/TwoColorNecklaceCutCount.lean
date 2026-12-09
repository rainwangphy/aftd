import AFTD.Prelude

/-!
# two_color_necklace_cut_count

Topic: fair_division   Node: a663f3d56b6e

Provenance: helper lemma. step towards two_color_necklace_three_cut_antipodal_walk_sharp_linear_rate

The number of cuts of a bisection B of an open necklace: the number of adjacent bead pairs on which B changes side.
-/

/-- The `cutsCount` local let of `two_color_necklace_three_cut_distance`, lifted to a global definition (verbatim, hence definitionally equal). -/
def two_color_necklace_cut_count {n : ℕ} (B : Fin n → Bool) : ℕ := match n with
  | 0 => 0
  | k + 1 => (Finset.univ.filter (fun (i : Fin k) => B i.castSucc ≠ B i.succ)).card

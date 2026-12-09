import AFTD.Prelude

/-!
# two_color_necklace_fair

Topic: fair_division   Node: e6ae4943d90c

Provenance: helper lemma. step towards two_color_necklace_three_cut_antipodal_walk_sharp_linear_rate

A bisection B of the open necklace N is fair if each colour appears equally often on each side.
-/

/-- The `isFair` local let of `two_color_necklace_three_cut_distance`, lifted to a global definition (verbatim, hence definitionally equal). -/
def two_color_necklace_fair {n : ℕ} (N B : Fin n → Bool) : Prop := ∀ c : Bool,
    2 * (Finset.univ.filter (fun (i : Fin n) => N i = c ∧ B i = false)).card =
      (Finset.univ.filter (fun (i : Fin n) => N i = c)).card

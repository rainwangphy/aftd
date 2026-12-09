import AFTD.Prelude

/-!
# two_color_necklace_flip

Topic: fair_division   Node: a211ec184c11

Provenance: helper lemma. step towards two_color_necklace_three_cut_antipodal_walk_sharp_linear_rate

B' is obtained from B by a flip: two beads of the same colour that lie on opposite sides exchange sides.
-/

/-- The `isFlip` local let of `two_color_necklace_three_cut_distance`, lifted to a global definition (verbatim, hence definitionally equal). -/
def two_color_necklace_flip {n : ℕ} (N B B' : Fin n → Bool) : Prop := ∃ i j : Fin n, i ≠ j ∧ N i = N j ∧ B i ≠ B j ∧
    B' i = B j ∧ B' j = B i ∧
    ∀ k : Fin n, k ≠ i → k ≠ j → B' k = B k

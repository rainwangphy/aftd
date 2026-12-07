import AFTD.Prelude
import AFTD.Kb.Tcs.RectangleTileable
import AFTD.Kb.Tcs.NotRectangleTileableTwoThreeOfOddOfNotThreeDvd

/-!
# tiling_two_three_threshold_negation

Topic: combinatorics   Node: 9ffa8a8a9a4b

Provenance: original. Related work: arXiv:2612.02855 Section 2.3

There is no threshold integer B such that every integer rectangle with dimensions m, n ≥ B can be tiled by integer squares of side lengths belonging to {2, 3}.
-/

/-- There is no threshold B such that all rectangles with dimensions at least B can be tiled by {2, 3}-squares. -/
theorem tiling_two_three_threshold_negation :
    ¬ ∃ (B : ℕ), ∀ (m n : ℕ), m ≥ B → n ≥ B → rectangle_tileable {2, 3} m n := by
  rintro ⟨B, hB⟩
  have h_tile := hB (3 * B + 1) (2 * B + 1) (by omega) (by omega)
  have h_odd : Odd (2 * B + 1) := ⟨B, rfl⟩
  have h_not_dvd : ¬ 3 ∣ (3 * B + 1) := by
    intro h
    have : (3 * B + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  exact not_rectangle_tileable_two_three_of_odd_of_not_three_dvd (3 * B + 1) (2 * B + 1) h_odd h_not_dvd h_tile

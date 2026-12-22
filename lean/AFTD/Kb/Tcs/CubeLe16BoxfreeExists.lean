import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.Gf8ParityBoxColoring
import AFTD.Kb.Tcs.Gf8ParityBoxColoringBoxFree

/-!
# cube_le16_boxfree_exists

Topic: combinatorics   Node: 38be67d9467d

Provenance: formalization of a published result. Source: pharmacist lemon, Explicit Finite-Field Colourings, Parity Doubling, and Exact Extremal Thresholds for Monochromatic Boxes in Three-Dimensional Grids (v1.0.0, Dec 2026), Theorem 1.1; submitted by PharmakonLemon as rainwangphy/aftd-platform issue #3; extends the box-free cubes of arXiv:2611.19635, Section 8, Problem 1

For every natural number n at most 16 there is a two-coloring of the cube grid [n] x [n] x [n] that is box-free: no axis-parallel box has all eight vertices of the same color.
-/

theorem cube_le16_boxfree_exists (n : ℕ) (hn : n ≤ 16) :
    ∃ f : Fin n → Fin n → Fin n → Bool, grid_box_free f := by
  refine ⟨fun x y z => gf8_parity_box_coloring ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
    ⟨z.val, by omega⟩, ?_⟩
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz h
  exact gf8_parity_box_coloring_box_free ⟨x₁.val, by omega⟩ ⟨x₂.val, by omega⟩
    ⟨y₁.val, by omega⟩ ⟨y₂.val, by omega⟩ ⟨z₁.val, by omega⟩ ⟨z₂.val, by omega⟩ hx hy hz h

import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.Gf8ParityBoxColoring
import AFTD.Kb.Tcs.Gf8ParityBoxColoringBoxFree

/-!
# rect16x16x18_boxfree_exists

Topic: combinatorics   Node: 7200213bd7a1

Provenance: formalization of a published result. Source: pharmacist lemon, Explicit Finite-Field Colourings, Parity Doubling, and Exact Extremal Thresholds for Monochromatic Boxes in Three-Dimensional Grids (v1.0.0, Dec 2026), Theorem 1.1; submitted by PharmakonLemon as rainwangphy/aftd-platform issue #3; extends the box-free cubes of arXiv:2611.19635, Section 8, Problem 1

There is a two-coloring of the grid [16] x [16] x [18] that is box-free: no axis-parallel box has all eight vertices of the same color.
-/

theorem rect16x16x18_boxfree_exists :
    ∃ f : Fin 16 → Fin 16 → Fin 18 → Bool, grid_box_free f :=
  ⟨gf8_parity_box_coloring, gf8_parity_box_coloring_box_free⟩

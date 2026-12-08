import AFTD.Prelude
import AFTD.Kb.Tcs.IsGridRectangle
import AFTD.Kb.Tcs.IsAxisAlignedGridRectangle

/-!
# is_tilted_grid_rectangle

Topic: combinatorics   Node: 5a5868045234

Provenance: formalization of a published result. Source: arXiv:2612.06440, Section 2.1

A grid rectangle C in Fin m × Fin h is tilted if it is not axis-aligned.
-/

/-- A grid rectangle is tilted if it is not axis-aligned. -/
def is_tilted_grid_rectangle (m h : ℕ) (C : Finset (Fin m × Fin h)) : Prop := is_grid_rectangle m h C ∧ ¬ is_axis_aligned_grid_rectangle m h C

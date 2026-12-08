import AFTD.Prelude

/-!
# is_axis_aligned_grid_rectangle

Topic: combinatorics   Node: f73035a9c0b3

Provenance: formalization of a published result. Source: arXiv:2612.06440, Section 2

A subset C of Fin m × Fin h is an axis-aligned rectangle if it is the product of a two-element subset of columns and a two-element subset of rows.
-/

/-- A grid rectangle is axis-aligned if it is the Cartesian product of two columns and two rows. -/
def is_axis_aligned_grid_rectangle (m h : ℕ) (C : Finset (Fin m × Fin h)) : Prop := ∃ (X : Finset (Fin m)) (Y : Finset (Fin h)), X.card = 2 ∧ Y.card = 2 ∧ C = X ×ˢ Y

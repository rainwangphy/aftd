import AFTD.Prelude

/-!
# is_grid_rectangle

Topic: combinatorics   Node: 3b30743edd4c

Provenance: formalization of a published result. Source: arXiv:2612.06440, Section 2

A four-element subset C of the grid Fin m × Fin h forms a lattice rectangle if its points can be labeled p₁, p₂, p₃, p₄ such that the diagonals p₁p₃ and p₂p₄ share the same midpoint and have equal Euclidean length.
-/

/-- A four-point subset of the h × m grid forms a lattice rectangle if its diagonals share the same midpoint and length. -/
def is_grid_rectangle (m h : ℕ) (C : Finset (Fin m × Fin h)) : Prop := C.card = 4 ∧
  ∃ (p₁ p₂ p₃ p₄ : Fin m × Fin h),
    C = {p₁, p₂, p₃, p₄} ∧
    (p₁.1.val : ℤ) + (p₃.1.val : ℤ) = (p₂.1.val : ℤ) + (p₄.1.val : ℤ) ∧
    (p₁.2.val : ℤ) + (p₃.2.val : ℤ) = (p₂.2.val : ℤ) + (p₄.2.val : ℤ) ∧
    ((p₁.1.val : ℤ) - (p₃.1.val : ℤ)) ^ 2 + ((p₁.2.val : ℤ) - (p₃.2.val : ℤ)) ^ 2 =
      ((p₂.1.val : ℤ) - (p₄.1.val : ℤ)) ^ 2 + ((p₂.2.val : ℤ) - (p₄.2.val : ℤ)) ^ 2

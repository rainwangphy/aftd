import AFTD.Prelude

/-!
# is_symmetric_cells

Topic: combinatorics   Node: 27abc4b5eb70

Provenance: formalization of a published result. Source: arXiv:2612.50637 Section 1

A finite set of cells P in the product of a type with itself is symmetric if it is invariant under transposing coordinates, that is, (r, c) is in P if and only if (c, r) is in P for all r and c.
-/

/-- A finite set of cells in α × α is symmetric if it is invariant under swapping coordinates. -/
def is_symmetric_cells {α : Type*} (P : Finset (α × α)) : Prop :=
  ∀ r c : α, (r, c) ∈ P ↔ (c, r) ∈ P

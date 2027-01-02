import AFTD.Prelude

/-!
# main_diagonal_cells

Topic: combinatorics   Node: 06c8ba841e1c

Provenance: formalization of a published result. Source: arXiv:2612.50637 Section 1

The main diagonal of the product of a finite type α with itself is the finset of all pairs (x, x) for x in α.
-/

/-- The main diagonal cells {(x, x) : x ∈ α} in α × α. -/
def main_diagonal_cells (α : Type*) [Fintype α] [DecidableEq α] : Finset (α × α) :=
  Finset.univ.image (fun x => (x, x))

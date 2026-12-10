import AFTD.Prelude

/-!
# list_swap

Topic: combinatorics   Node: 6ca8672dcfcf

Provenance: original. Related work: folklore

Swaps the elements at indices i and j of a list l, leaving l unchanged if either index is out of bounds.
-/

/-- Swap elements at two indices in a list. -/
def list_swap {α : Type*} (l : List α) (i j : ℕ) : List α :=
  match l[i]?, l[j]? with
  | some a, some b => (l.set i b).set j a
  | _, _ => l

import AFTD.Prelude

/-!
# insert_permutation

Topic: combinatorics   Node: b9397e2a0052

Provenance: formalization of a published result. Source: arXiv:2612.40442:97

Inserting value j into a list w at index k increments all entries of w that are at least j by 1, and inserts j at index k.
-/

/-- Insertion of value j into a list w at index k, shifting entries at least j by 1. -/
def insert_permutation (w : List ℕ) (j : ℕ) (k : ℕ) : List ℕ :=
  let w' := w.map (fun x => if x ≥ j then x + 1 else x)
  (w'.take k) ++ [j] ++ (w'.drop k)

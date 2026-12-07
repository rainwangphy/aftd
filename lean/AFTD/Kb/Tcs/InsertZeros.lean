import AFTD.Prelude

/-!
# insertZeros

Topic: combinatorics   Node: 6dc182b844b6

Provenance: formalization of a published result. Source: arXiv:2612.05172 Def. 3.1

For a binary word u of length n and an insertion vector x in N^n, insertZeros n u x inserts x_t zeros immediately after position t for each t.
-/

/-- Simultaneous insertion of zeros into a binary word according to an insertion vector x. -/
def insertZeros (n : ℕ) (u : Fin n → Bool) (x : Fin n → ℕ) : List Bool :=
  (List.ofFn fun i : Fin n => u i :: List.replicate (x i) false).flatten

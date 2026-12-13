import AFTD.Prelude

/-!
# circular_distance

Topic: quantum   Node: 1f6ea9d97216

Provenance: formalization of a published result. Source: arXiv:2612.15316

The circular distance between two vertices i and j on an n-cycle, defined as min(|i - j|, n - |i - j|) using integer representatives in {0, ..., n-1}.
-/

/-- Circular distance between two elements of Fin n along the cycle Z/nZ. -/
def circular_distance (n : ℕ) (i j : Fin n) : ℕ :=
  let d := ((i.val : ℤ) - (j.val : ℤ)).natAbs
  min d (n - d)

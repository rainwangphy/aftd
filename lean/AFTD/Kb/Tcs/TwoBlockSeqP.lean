import AFTD.Prelude

/-!
# two_block_seq_P

Topic: combinatorics   Node: abcf29b29793

Provenance: formalization of a published result. Source: scout/2612-48612-exact-book-ramsey-numbers-from-two-block-constructions-and.md:224

The sequence P : ZMod m → ℤ defined by P(0) = 2|A| - m + 1, P(j) = 1 for non-zero j ∈ A, and P(j) = -1 for non-zero j ∉ A.
-/

/-- The sequence P on ZMod m taking value 2|A| - m + 1 at 0, 1 on A, and -1 otherwise. -/
def two_block_seq_P (m : ℕ) (A : Finset (ZMod m)) (j : ZMod m) : ℤ :=
  if j = 0 then 2 * (A.card : ℤ) - (m : ℤ) + 1
  else if j ∈ A then 1
  else -1

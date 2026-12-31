import AFTD.Prelude

/-!
# posSemidef_sum_entries_nonneg

Topic: combinatorics   Node: 947b414887e5

Provenance: helper lemma. folklore

For any finite type n with decidable equality and any positive semidefinite real matrix M of size n by n, the sum over all pairs (i, j) of M i j is nonnegative.
-/

open Matrix in
open BigOperators in
/-- The sum of all entries of a real positive semidefinite matrix is nonnegative. -/
lemma posSemidef_sum_entries_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosSemidef) :
    0 ≤ ∑ i : n, ∑ j : n, M i j := by
  have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hM (fun _ : n => (1 : ℝ))
  simpa [dotProduct, mulVec, Matrix.mul_apply] using h

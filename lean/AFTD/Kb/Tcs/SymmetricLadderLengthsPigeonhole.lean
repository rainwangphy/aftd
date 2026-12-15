import AFTD.Prelude

/-!
# symmetric_ladder_lengths_pigeonhole

Topic: learning   Node: c06d79210c67

Provenance: helper lemma. arXiv:2612.17912 Lemma 4.3

For any natural numbers n and index partition sizes i0, i1, j0, j1 satisfying i0 + i1 = n and j0 + j1 = n, the sum of lengths (i1 + j0 + 1) + (i0 + j1) equals 2n + 1, so either n < i1 + j0 + 1 or n < i0 + j1.
-/

/-- Pigeonhole arithmetic for symmetric ladder gluing: four partition sizes summing pairwise to n have one combination exceeding n. -/
theorem symmetric_ladder_lengths_pigeonhole (n : ℕ) (i0 i1 j0 j1 : ℕ)
    (hi : i0 + i1 = n) (hj : j0 + j1 = n) :
    n < i1 + j0 + 1 ∨ n < i0 + j1 := by
  omega

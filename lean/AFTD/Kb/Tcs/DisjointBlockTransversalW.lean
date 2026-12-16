import AFTD.Prelude

/-!
# disjoint_block_transversal_W

Topic: combinatorics   Node: 802230b153bd

Provenance: formalization of a published result. Source: OP-3734

For integers s ≥ 2 and 2 ≤ j ≤ s, W_j is defined as 1 - 2(1 - 1/s)^j + (1 - 2/s)^j + (j/s^2)(1 - 2/s)^(j-1).
-/

/-- The minimal hitting set weight W_j of two disjoint size-j queries in j blocks of size s. -/
noncomputable def disjoint_block_transversal_W (s j : ℕ) : ℝ := 1 - 2 * (1 - 1 / (s : ℝ)) ^ j + (1 - 2 / (s : ℝ)) ^ j +
    ((j : ℝ) / (s : ℝ) ^ 2) * (1 - 2 / (s : ℝ)) ^ (j - 1)

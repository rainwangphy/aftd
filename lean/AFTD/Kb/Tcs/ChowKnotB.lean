import AFTD.Prelude

/-!
# chow_knot_b

Topic: combinatorics   Node: dfdb4f2e6b58

Provenance: formalization of a published result. Source: scout/2612-30196-thirty-conjectures-in-boolean-function-analysis.md:325

For each odd integer j ≥ 1, the knot value b_j is defined as 2^{1-j} * Nat.choose (j - 1) ((j - 1) / 2).
-/

/-- The Chow knot value b_j = 2^{1-j} * choose(j-1, (j-1)/2) for odd integer j. -/
noncomputable def chow_knot_b (j : ℕ) : ℝ := (2 : ℝ) ^ (1 - (j : ℤ)) * (Nat.choose (j - 1) ((j - 1) / 2) : ℝ)

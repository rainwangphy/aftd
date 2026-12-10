import AFTD.Prelude

/-!
# base_progression

Topic: combinatorics   Node: 68dee93e5d8d

Provenance: formalization of a published result. Source: arXiv:2612.10695, "Ordered Linear Dependence and Subset-Sum Rank", Section 1

For a natural number N, the base progression of length N is the finite set of real numbers {(N : ℝ) ^ i | i ∈ Finset.range N}, that is, {N^0, N^1, ..., N^(N-1)}.
-/

/-- The base progression of length N, defined as the set of powers {1, N, N^2, ..., N^(N-1)} in ℝ. -/
noncomputable def base_progression (N : ℕ) : Finset ℝ := (Finset.range N).image (fun i => (N : ℝ) ^ i)

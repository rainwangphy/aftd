import AFTD.Prelude
import AFTD.Kb.Tcs.SubsetSumRank
import AFTD.Kb.Tcs.BaseProgression

/-!
# base_subset_sum_rank

Topic: combinatorics   Node: 89012beddb7b

Provenance: formalization of a published result. Source: arXiv:2612.10695, "Ordered Linear Dependence and Subset-Sum Rank", Section 1

For a natural number N, the base subset-sum rank R_N(N) is the subset-sum rank of the base progression of length N.
-/

/-- The subset-sum rank R_N(N) of the base progression {1, N, ..., N^(N-1)}. -/
noncomputable def base_subset_sum_rank (N : ℕ) : ℕ := subset_sum_rank (base_progression N)

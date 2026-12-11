import AFTD.Prelude
import AFTD.Kb.Tcs.RankSandwichLe

/-!
# scalar_compression_rank_one_proj_zero

Topic: quantum   Node: 886ccf450de0

Provenance: helper lemma. arXiv:2612.14414 Proposition 3

If a matrix P has rank 2 and matrix A has rank at most 1, and the compression P * A * P equals c • P for some complex scalar c, then c = 0.
-/

/-- A scalar compression of a rank-at-most-one matrix onto a rank-two subspace must have vanishing scalar. -/
theorem scalar_compression_rank_one_proj_zero
    {n : Type*} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ)
    (hP_rank : P.rank = 2) (hA_rank : A.rank ≤ 1) (c : ℂ)
    (h_comp : P * A * P = c • P) :
    c = 0 := by
  by_contra hc
  have hrank : (c • P).rank = P.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors P (mem_nonZeroDivisors_of_ne_zero hc)
  have hle : (P * A * P).rank ≤ A.rank := rank_sandwich_le P A
  rw [h_comp, hrank, hP_rank] at hle
  omega

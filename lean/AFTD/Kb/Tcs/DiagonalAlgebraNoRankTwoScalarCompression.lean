import AFTD.Prelude
import AFTD.Kb.Tcs.SumDiagonalSingleOne
import AFTD.Kb.Tcs.RankSandwichLe
import AFTD.Kb.Tcs.RankDiagonalSingleLeOne
import AFTD.Kb.Tcs.ScalarCompressionRankOneProjZero

/-!
# diagonal_algebra_no_rank_two_scalar_compression

Topic: quantum   Node: f89282dca10e

Provenance: formalization of a published result. Source: arXiv:2612.14414 Proposition 3 -- Rank-two scalar compressions and the dimension threshold for a correctable qubit

For any finite type n with decidable equality, the diagonal subalgebra of complex n-by-n matrices admits no rank-two scalar compression: if P is a rank-two orthogonal projection (P * P = P and P.IsHermitian with P.rank = 2), then it is not the case that for every a : n there exists a complex scalar c such that P * Matrix.diagonal (Pi.single a 1 : n → ℂ) * P = c • P.
-/

/-- Obstruction to rank-two scalar compressions from the diagonal algebra: no rank-two orthogonal projection compresses all standard diagonal projectors to scalars. -/
theorem diagonal_algebra_no_rank_two_scalar_compression
    (n : Type*) [Fintype n] [DecidableEq n] (P : Matrix n n ℂ)
    (hP_proj : P * P = P) (hP_herm : P.IsHermitian) (hP_rank : P.rank = 2) :
    ¬ (∀ a : n, ∃ c : ℂ, P * Matrix.diagonal (Pi.single a 1 : n → ℂ) * P = c • P) := by
  have _ := hP_herm
  intro h
  have h_zero : ∀ a : n, P * Matrix.diagonal (Pi.single a 1 : n → ℂ) * P = 0 := by
    intro a
    obtain ⟨c, hc⟩ := h a
    have h_c : c = 0 := scalar_compression_rank_one_proj_zero P _ hP_rank (rank_diagonal_single_le_one a) c hc
    rw [hc, h_c, zero_smul]
  have h_sum : ∑ a : n, (P * Matrix.diagonal (Pi.single a 1 : n → ℂ) * P) = 0 := by
    simp [h_zero]
  have h_distrib : ∑ a : n, (P * Matrix.diagonal (Pi.single a 1 : n → ℂ) * P) =
      P * (∑ a : n, Matrix.diagonal (Pi.single a 1 : n → ℂ)) * P := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [h_distrib, sum_diagonal_single_one, mul_one, hP_proj] at h_sum
  have h_rank_zero : P.rank = 0 := by
    rw [h_sum, Matrix.rank_zero]
  rw [hP_rank] at h_rank_zero
  norm_num at h_rank_zero

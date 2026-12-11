import AFTD.Prelude
import AFTD.Kb.Optimization.HasNonnegFactorization

/-!
# matrix_nonneg_rank

Topic: integer_programming   Node: 18f13d4b0fe0

Provenance: formalization of a published result. Source: arXiv:2612.14834 Section 2

The nonnegative rank of a real matrix M is the infimum of the set of natural numbers r such that M has a nonnegative factorization of size r.
-/

/-- The nonnegative rank of a real matrix M is the infimum of the sizes of its nonnegative factorizations. -/
noncomputable def matrix_nonneg_rank {m n : Type*} (M : Matrix m n ℝ) : ℕ := sInf {r : ℕ | HasNonnegFactorization M r}

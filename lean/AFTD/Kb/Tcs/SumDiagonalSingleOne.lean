import AFTD.Prelude

/-!
# sum_diagonal_single_one

Topic: quantum   Node: 0133bf72fb2d

Provenance: helper lemma. arXiv:2612.14414 Proposition 3

For any finite type n with decidable equality and any semiring R, the sum over all a : n of the diagonal matrices Matrix.diagonal (Pi.single a 1 : n → R) equals the n-by-n identity matrix 1.
-/

/-- The sum of the standard rank-one diagonal projection matrices over all coordinates equals the identity matrix. -/
theorem sum_diagonal_single_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] :
    (∑ a : n, Matrix.diagonal (Pi.single a 1 : n → R)) = 1 := by
  rw [← Matrix.sum_single_one (m := n) (α := R)]
  exact Finset.sum_congr rfl fun a _ => Matrix.diagonal_single a 1

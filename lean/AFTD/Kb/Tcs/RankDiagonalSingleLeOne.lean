import AFTD.Prelude

/-!
# rank_diagonal_single_le_one

Topic: quantum   Node: 4cd6609285b5

Provenance: helper lemma. arXiv:2612.14414 Proposition 3

For any finite type n with decidable equality, any field R, and any index a : n, the rank of the diagonal matrix Matrix.diagonal (Pi.single a (1 : R)) is at most 1.
-/

/-- The rank of a standard diagonal basis projection matrix is at most one. -/
theorem rank_diagonal_single_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Field R] (a : n) :
    (Matrix.diagonal (Pi.single a 1 : n → R)).rank ≤ 1 := by
  classical
  rw [Matrix.rank_diagonal]
  rw [Fintype.card_le_one_iff]
  intro x y
  apply Subtype.ext
  have hx : (x : n) = a := by
    by_contra h
    have : (Pi.single a (1 : R) : n → R) x = 0 := Pi.single_eq_of_ne h 1
    exact x.property this
  have hy : (y : n) = a := by
    by_contra h
    have : (Pi.single a (1 : R) : n → R) y = 0 := Pi.single_eq_of_ne h 1
    exact y.property this
  rw [hx, hy]

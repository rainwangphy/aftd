import AFTD.Prelude

/-!
# rank_sandwich_le

Topic: quantum   Node: bdd271cc056f

Provenance: helper lemma. arXiv:2612.14414 Proposition 3

For any square complex matrices P and A, the rank of the compressed matrix P * A * P is at most the rank of A.
-/

/-- The rank of a compressed matrix P * A * P is bounded by the rank of A. -/
theorem rank_sandwich_le {n : Type*} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ) :
    (P * A * P).rank ≤ A.rank := by
  calc (P * A * P).rank ≤ (P * A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank := Matrix.rank_mul_le_right _ _

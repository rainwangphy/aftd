import AFTD.Prelude

/-!
# rank_mul_mul_le_middle

Topic: quantum   Node: cdd1ee8be4f1

Provenance: helper lemma. arXiv:2612.14414, Proposition 3

For any complex matrices P and A of size n, the rank of P * A * P is at most the rank of A.
-/

/-- Rank of P * A * P is bounded by the rank of A. -/
theorem rank_mul_mul_le_middle {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : (P * A * P).rank ≤ A.rank := (Matrix.rank_mul_le_left (P * A) P).trans (Matrix.rank_mul_le_right P A)

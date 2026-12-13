import AFTD.Prelude

/-!
# isHermitian_sandwich

Topic: quantum   Node: 367c63ba23aa

Provenance: helper lemma. arXiv:2612.15316

For any complex Hermitian matrix S and Hermitian matrix Q, the sandwich product Q S Q is also Hermitian.
-/

/-- The compression Q S Q of a Hermitian matrix S by a Hermitian matrix Q is Hermitian. -/
theorem isHermitian_sandwich {d : Type*} [Fintype d] [DecidableEq d] (S Q : Matrix d d ℂ) (hS : S.IsHermitian) (hQ : Q.IsHermitian) : (Q * S * Q).IsHermitian := by
  dsimp [Matrix.IsHermitian] at *
  simp only [Matrix.conjTranspose_mul, hS, hQ, Matrix.mul_assoc]

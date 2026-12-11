import AFTD.Prelude

/-!
# gl_row_ne_zero

Topic: algebraic_complexity   Node: 85cd3867f273

Provenance: helper lemma. arXiv:2612.14642 Lemma 1 proof

For any invertible matrix X in GL (Fin n) (ZMod 2) and any index k : Fin n, the k-th row of X is nonzero.
-/

open Matrix in
/-- Every row of an invertible matrix over ZMod 2 is nonzero. -/
theorem gl_row_ne_zero (n : ℕ) (X : GL (Fin n) (ZMod 2)) (k : Fin n) :
    (↑X : Matrix (Fin n) (Fin n) (ZMod 2)) k ≠ 0 := by
  intro hk
  have h : (↑X : Matrix (Fin n) (Fin n) (ZMod 2)) *
      (↑(X⁻¹) : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
    simpa using congrArg Units.val (Units.mul_inv X)
  have hkk : ((↑X : Matrix (Fin n) (Fin n) (ZMod 2)) *
      (↑(X⁻¹) : Matrix (Fin n) (Fin n) (ZMod 2))) k k = 1 := by
    rw [h, Matrix.one_apply_eq]
  have hzero : ((↑X : Matrix (Fin n) (Fin n) (ZMod 2)) *
      (↑(X⁻¹) : Matrix (Fin n) (Fin n) (ZMod 2))) k k = 0 := by
    rw [Matrix.mul_apply]
    simp [hk]
  rw [hzero] at hkk
  exact zero_ne_one hkk

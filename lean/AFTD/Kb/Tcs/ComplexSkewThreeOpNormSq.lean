import AFTD.Prelude

/-!
# complex_skew_three_op_norm_sq

Topic: quantum   Node: 56e4c2f6dcca

Provenance: helper lemma. Auxiliary result for the coherence and coordinate cut comparison in OP-4063.

For a complex three by three matrix S satisfying Sᵀ = −S, its squared Euclidean operator norm is the sum of squared moduli of the three entries strictly above the diagonal.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem complex_skew_three_op_norm_sq (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hs : Sᵀ = -S) :
    ‖S‖ ^ 2 = Complex.normSq (S 0 1) + Complex.normSq (S 0 2) + Complex.normSq (S 1 2) := by
  by_cases hz : S = 0
  · simp [hz]
  let c := Complex.normSq (S 0 1) + Complex.normSq (S 0 2) + Complex.normSq (S 1 2)
  have hc : 0 ≤ c := add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)
  have h (i j : Fin 3) : S j i = - S i j := congrArg (fun M => M i j) hs
  have hd (i : Fin 3) : S i i = 0 := by
    have : 2 * S i i = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h i i
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hmul : S * Sᴴ * S = (c : ℂ) • S := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hd, h 0 1, h 0 2, h 1 2, c,
        Complex.normSq_eq_conj_mul_self] <;> ring
  have hsq : (Sᴴ * S)ᴴ * (Sᴴ * S) = (c : ℂ) • (Sᴴ * S) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S, hmul, Matrix.mul_smul]
  have he := congrArg norm hsq
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc, Matrix.l2_opNorm_conjTranspose_mul_self] at he
  rw [sq]
  exact mul_right_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hz)) he

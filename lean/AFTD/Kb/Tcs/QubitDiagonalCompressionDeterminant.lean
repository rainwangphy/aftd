import AFTD.Prelude

/-!
# qubit_diagonal_compression_determinant

Topic: quantum   Node: c20acd7cee46

Provenance: helper lemma. Auxiliary result for the coherence and coordinate cut comparison in OP-4063.

For any real diagonal p and complex n by 2 matrix Q, twice the real part of det(Q* diag(p) Q) equals the sum over all ordered pairs j,k of pⱼ pₖ times the squared modulus of Qⱼ₀ Qₖ₁ − Qⱼ₁ Qₖ₀.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem qubit_diagonal_compression_determinant {n : ℕ}
    (p : Fin n → ℝ) (Q : Matrix (Fin n) (Fin 2) ℂ) :
    2 * (Qᴴ * Matrix.diagonal (fun j => (p j : ℂ)) * Q).det.re =
      ∑ j, ∑ k, p j * p k * Complex.normSq (Q j 0 * Q k 1 - Q j 1 * Q k 0) := by
  let b (j k : Fin n) : ℂ := (star (Q j 0) * (p j : ℂ) * Q j 0) *
    (star (Q k 1) * (p k : ℂ) * Q k 1) -
    (star (Q j 0) * (p j : ℂ) * Q j 1) * (star (Q k 1) * (p k : ℂ) * Q k 0)
  have hd : (Qᴴ * Matrix.diagonal (fun j => (p j : ℂ)) * Q).det =
      ∑ j, ∑ k, b j k := by
    simp only [Matrix.det_fin_two, Matrix.mul_apply (N := Q),
      Matrix.mul_diagonal, Matrix.conjTranspose_apply, Finset.sum_mul_sum, b,
      Finset.sum_sub_distrib]
  have h : 2 * (Qᴴ * Matrix.diagonal (fun j => (p j : ℂ)) * Q).det =
      ((∑ j, ∑ k, p j * p k * Complex.normSq (Q j 0 * Q k 1 - Q j 1 * Q k 0) : ℝ) : ℂ) := by
    rw [hd, two_mul]
    conv_lhs => lhs; rw [Finset.sum_comm]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b, Complex.normSq_eq_conj_mul_self, Complex.star_def, map_sub, map_mul]
    ring
  simpa using congrArg Complex.re h

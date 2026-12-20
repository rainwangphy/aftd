import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixCoordinateCut

/-!
# matrix_coordinate_cut_singleton_sq

Topic: quantum   Node: b172f12d7548

Provenance: helper lemma. Auxiliary result for the coherence and coordinate cut comparison in OP-4063.

If Sᵢᵢ = 0 then the squared Euclidean operator norm of the cut from {i} to its complement equals the sum of squared moduli of row i.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem matrix_coordinate_cut_singleton_sq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) (hi : S i i = 0) :
    ‖matrix_coordinate_cut S {i}‖ ^ 2 = ∑ j, Complex.normSq (S i j) := by
  let M := matrix_coordinate_cut S {i}
  have he (j k : Fin n) : M j k = if j = i then S i k else 0 := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i <;> simp [M, matrix_coordinate_cut, hk, hi]
    · simp [M, matrix_coordinate_cut, hj]
  let c := ∑ j, Complex.normSq (S i j)
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hmat : M * Mᴴ = Matrix.diagonal (Pi.single i (c : ℂ)) := by
    ext j k : 1
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j k
      simp [Matrix.mul_apply, he, Complex.star_def, Complex.mul_conj, c]
    · simp [Matrix.mul_apply, he, hj, hk, Matrix.diagonal_apply, Ne.symm hk]
    · simp [Matrix.mul_apply, he, hj, hk, Matrix.diagonal_apply]
    · simp [Matrix.mul_apply, he, hj, hk, Matrix.diagonal_apply, Pi.single_eq_of_ne hj]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
  rw [Matrix.conjTranspose_conjTranspose, hmat, Matrix.l2_opNorm_diagonal, Pi.norm_single,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, Matrix.l2_opNorm_conjTranspose] at h
  exact (sq ‖M‖).trans h.symm

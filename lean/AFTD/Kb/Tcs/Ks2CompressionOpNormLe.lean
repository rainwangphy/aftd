import AFTD.Prelude

/-!
# ks2_compression_op_norm_le

Topic: np_completeness   Node: 746cde96cf26

Provenance: helper lemma. Helper for the two-copy separation of repeated frame directions in OP-2182, arXiv:2611.27740, Section 4.

The operator norm of the first diagonal block of a matrix acting on two copies of a Euclidean space is at most the operator norm of the whole matrix.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

theorem ks2_compression_op_norm_le {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) M.toBlocks₁₁‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d ⊕ Fin d) M‖ := by
  let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d ⊕ Fin d) M
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  let z : EuclideanSpace ℂ (Fin d ⊕ Fin d) := WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (fun _ => 0))
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [z, Fintype.sum_sum_type]
  have he (j : Fin d) : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) M.toBlocks₁₁ x) j =
      f z (Sum.inl j) := by
    change (∑ k, M (Sum.inl j) (Sum.inl k) * x k) = ∑ k, M (Sum.inl j) k * z k
    simp [Fintype.sum_sum_type, z]
  calc
    _ ≤ ‖f z‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
      simp_rw [he]
      apply Real.sqrt_le_sqrt
      exact le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg _))
    _ ≤ _ := by simpa only [hz] using f.le_opNorm z

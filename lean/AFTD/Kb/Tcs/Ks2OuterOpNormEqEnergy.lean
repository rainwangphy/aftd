import AFTD.Prelude

/-!
# ks2_outer_op_norm_eq_energy

Topic: np_completeness   Node: 59b971111780

Provenance: helper lemma. Helper for the two-copy separation of repeated frame directions in OP-2182, arXiv:2611.27740, Section 4.

The spectral norm of the outer product of a vector with itself equals its squared Euclidean norm.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

theorem ks2_outer_op_norm_eq_energy {d : ℕ} (v : Fin d → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (Matrix.vecMulVec v (star v))‖ =
      ∑ j, ‖v j‖^2 := by
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  have he : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (Matrix.vecMulVec v (star v)) =
      InnerProductSpace.rankOne ℂ x x := by
    ext y j
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.inner_apply, RCLike.inner_apply, x, Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
  rw [he, InnerProductSpace.norm_rankOne, ← sq, EuclideanSpace.norm_sq_eq]

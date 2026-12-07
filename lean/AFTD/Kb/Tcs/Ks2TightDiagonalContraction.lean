import AFTD.Prelude

/-!
# ks2_tight_diagonal_contraction

Topic: np_completeness   Node: 3801e91a50b7

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

If a finite complex frame sums in outer products to the identity, weighting the individual outer products by arbitrary complex scalars of absolute value at most E gives a matrix of spectral norm at most E, for any nonnegative E. Factor the matrix through a diagonal operator using the frame synthesis matrix.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
abbrev ks2_vouter {D : Type*} (v : D → ℂ) : Matrix D D ℂ := Matrix.vecMulVec v (star v)

theorem ks2_tight_diagonal_contraction {d n : ℕ} (v : Fin n → Fin d → ℂ)
    (ht : ∑ i, ks2_vouter (v i) = 1) (t : Fin n → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (he : ∀ i, ‖t i‖ ≤ E) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (∑ i, t i • ks2_vouter (v i))‖ ≤ E := by
  let F : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun j i => v i j
  have hFF : F * F.conjTranspose = 1 := by
    rw [← ht]
    ext i j
    simp [F, Matrix.mul_apply, Matrix.sum_apply, ks2_vouter, Matrix.vecMulVec_apply]
  have hnorm1 : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hprod := Matrix.l2_opNorm_conjTranspose_mul_self F.conjTranspose
  rw [Matrix.conjTranspose_conjTranspose, hFF, Matrix.l2_opNorm_conjTranspose] at hprod
  have hF : ‖F‖ ≤ 1 := by nlinarith [norm_nonneg F, sq_nonneg (‖F‖-1)]
  have hdiag : ‖(Matrix.diagonal t : Matrix (Fin n) (Fin n) ℂ)‖ ≤ E := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hE).2 he
  have hrep : (∑ i, t i • ks2_vouter (v i)) = (F * Matrix.diagonal t) * F.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.conjTranspose_apply, ks2_vouter, Matrix.vecMulVec_apply,
      Pi.star_apply, F, Matrix.of_apply]
    apply sum_congr rfl
    intro _ _
    ring
  rw [Matrix.l2_opNorm_toEuclideanCLM, hrep]
  calc
    _ ≤ ‖F * Matrix.diagonal t‖ * ‖F.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖F‖ * ‖Matrix.diagonal t‖) * ‖F.conjTranspose‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * E) * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring

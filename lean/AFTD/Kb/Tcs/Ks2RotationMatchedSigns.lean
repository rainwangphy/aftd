import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CompressionOpNormLe
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2RotationArbitrarySigns
import AFTD.Kb.Tcs.Ks2RotationFamilyNodup
import AFTD.Kb.Tcs.Ks2RotationUniformLoss
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction
import AFTD.Kb.Tcs.Ks2InstanceVector

/-!
# ks2_rotation_matched_signs

Topic: np_completeness   Node: 2a6022d583a1

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For an arbitrary scaled-rational input with coordinate lists of the specified dimension and any original signing, assigning the same sign to both rotated copies gives exactly the original spectral discrepancy. The lifted signed matrix is two diagonal copies of the original signed matrix, up to a coordinate permutation.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_diag_op_norm_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d ⊕ Fin d)
      (Matrix.fromBlocks M 0 0 M)‖ =
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) M‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) M
  refine le_antisymm ?_ (by simpa using ks2_compression_op_norm_le (Matrix.fromBlocks M 0 0 M))
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  let a : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j => x (Sum.inl j))
  let b : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j => x (Sum.inr j))
  let Y := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d ⊕ Fin d) (Matrix.fromBlocks M 0 0 M) x
  have ha (j : Fin d) : Y (Sum.inl j) = T a j := by
    change (∑ k, (Matrix.fromBlocks M 0 0 M) (Sum.inl j) k * x k) = ∑ k, M j k * a k
    simp [Fintype.sum_sum_type, a]
  have hb (j : Fin d) : Y (Sum.inr j) = T b j := by
    change (∑ k, (Matrix.fromBlocks M 0 0 M) (Sum.inr j) k * x k) = ∑ k, M j k * b k
    simp [Fintype.sum_sum_type, b]
  have hx : ‖x‖^2 = ‖a‖^2 + ‖b‖^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, a, b]
  have hy : ‖Y‖^2 = ‖T a‖^2 + ‖T b‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ha, hb]
  change ‖Y‖ ≤ ‖T‖ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hy, mul_pow, hx, mul_add]
  exact add_le_add (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm a) 2)
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm b) 2)

theorem ks2_rotation_pair_outer {D : Type*} (k : ℕ) (v : D → ℂ) :
    ks2_vouter (ks2_rotated k false v) + ks2_vouter (ks2_rotated k true v) =
    Matrix.fromBlocks (ks2_vouter v) 0 0 (ks2_vouter v) := by
  have h : (ks2_rotation_cos k : ℂ)^2 + (ks2_rotation_sin k : ℂ)^2 = 1 := by
    exact_mod_cast ks2_rotation_unit k
  have hrev : (ks2_rotation_sin k : ℂ)^2 + (ks2_rotation_cos k : ℂ)^2 = 1 := (add_comm _ _).trans h
  simp only [ks2_rotated, ks2_lift_coords_outer, Matrix.fromBlocks_add, ks2_rotation_x,
    ks2_rotation_y, Bool.false_eq_true, if_false, if_true, Rat.cast_neg, neg_sq,
    ← add_smul, h, hrev, one_smul]
  congr 1 <;> first | (module) | (module <;> linear_combination h)

theorem ks2_signed_pair_sum {n d : ℕ} (k : Fin n → ℕ) (v : Fin n → Fin d → ℂ)
    (s : Fin n → ℂ) :
    (∑ i, (s i • ks2_vouter (ks2_rotated (k i) false (v i)) +
      s i • ks2_vouter (ks2_rotated (k i) true (v i)))) =
    Matrix.fromBlocks (∑ i, s i • ks2_vouter (v i)) 0 0 (∑ i, s i • ks2_vouter (v i)) := by
  simp_rw [← smul_add, ks2_rotation_pair_outer, Matrix.fromBlocks_smul, smul_zero]
  ext a b
  cases a <;> cases b <;> simp [Matrix.sum_apply, Matrix.fromBlocks]

theorem ks2_rotation_matched_signs {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (s : Fin n → Bool) :
    ks2_indexed_discrepancy (d+d) (ks2_rotation_family K p) (fun i => s (ks2_rotation_key i).1) =
    ks2_indexed_discrepancy d p s := by
  let M := ∑ i, ((ks2_sign (s (ks2_rotation_key i).1) : ℝ) : ℂ) •
    ks2_instance_outer (d+d) (ks2_rotation_family K p i)
  let e := finSumFinEquiv (m := d) (n := d)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (d+d)) M‖ = _
  rw [← ks2_reindex_op_norm e M]
  have hh := ks2_rotation_family_signed_matrix K p hp
    (fun i => ((ks2_sign (s (ks2_rotation_key i).1) : ℝ) : ℂ))
  simp only [ks2_rotation_key, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr] at hh
  dsimp only [e,M,ks2_rotation_key]
  rw [hh, ks2_signed_pair_sum, ks2_diag_op_norm_eq]
  rfl

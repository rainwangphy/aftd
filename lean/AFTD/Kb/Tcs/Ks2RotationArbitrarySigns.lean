import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2RotationFamilyNodup
import AFTD.Kb.Tcs.Ks2RotationUniformLoss
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction

/-!
# ks2_rotation_arbitrary_signs

Topic: np_completeness   Node: 3df88638e558

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For the explicit scaled-rational output produced in twice the dimension from a tight input with correctly sized coordinate lists, the discrepancy for the first half of any output signing on the original frame is at most the output discrepancy plus 8/K². This holds for every integer K at least 3.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_indexed_discrepancy {n : ℕ} (d : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (s : Fin n → Bool) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
    (∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_instance_outer d (p i))‖

theorem ks2_reindex_op_norm_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (M : Matrix B B ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) (M.submatrix e e)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := B) M‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := B) M
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  let z : EuclideanSpace ℂ B := WithLp.toLp 2 (fun i => x (e.symm i))
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← e.sum_comp (fun i => ‖z i‖^2)]
    simp [z]
  have hh (i : A) : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) (M.submatrix e e) x) i =
      T z (e i) := by
    change (∑ j, M (e i) (e j) * x j) = ∑ j, M (e i) j * z j
    rw [← e.sum_comp (fun j => M (e i) j * z j)]
    simp [z]
  have hy : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) (M.submatrix e e) x‖ = ‖T z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← e.sum_comp (fun i => ‖T z i‖^2)]
    simp_rw [hh]
  rw [hy]
  simpa only [hz] using T.le_opNorm z

theorem ks2_reindex_op_norm {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (e : A ≃ B) (M : Matrix B B ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) (M.submatrix e e)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := B) M‖ := by
  refine le_antisymm (ks2_reindex_op_norm_le e M) ?_
  have hh : (M.submatrix e e).submatrix e.symm e.symm = M := by ext i j; simp
  simpa only [hh] using ks2_reindex_op_norm_le e.symm (M.submatrix e e)

theorem ks2_rotation_family_signed_matrix {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (z : Fin (n+n) → ℂ) :
    (∑ i, z i • ks2_instance_outer (d+d) (ks2_rotation_family K p i)).submatrix
      (finSumFinEquiv (m := d) (n := d)) finSumFinEquiv =
    ∑ i : Fin n,
      (z (Fin.castAdd n i) • ks2_vouter (ks2_rotated (K+i.val) false (ks2_instance_vector d (p i))) +
       z (Fin.natAdd n i) • ks2_vouter (ks2_rotated (K+i.val) true (ks2_instance_vector d (p i)))) := by
  ext j l
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, sum_add_distrib]
  rw [Fin.sum_univ_add]
  congr 1 <;> apply sum_congr rfl <;> intro i hi
  · have h := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ => M j l)
      (ks2_rotation_family_outer K p hp (Fin.castAdd n i))
    simpa only [ks2_rotation_key, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply] using congrArg (z (Fin.castAdd n i) * ·) h
  · have h := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ => M j l)
      (ks2_rotation_family_outer K p hp (Fin.natAdd n i))
    simpa only [ks2_rotation_key, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply] using congrArg (z (Fin.natAdd n i) * ·) h

theorem ks2_rotation_arbitrary_signs {n d : ℕ} (K : ℕ) (hK : 3 ≤ K) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (ht : ∑ i, ks2_instance_outer d (p i) = 1) (s : Fin (n+n) → Bool) :
    ks2_indexed_discrepancy d p (fun i => s (Fin.castAdd n i)) ≤
      ks2_indexed_discrepancy (d+d) (ks2_rotation_family K p) s + 8/(K:ℝ)^2 := by
  unfold ks2_indexed_discrepancy
  rw [← ks2_reindex_op_norm (finSumFinEquiv (m := d) (n := d))
    (∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_instance_outer (d+d) (ks2_rotation_family K p i)),
    ks2_rotation_family_signed_matrix K p hp]
  exact ks2_rotation_uniform_loss hK (fun i : Fin n => K+i.val) (fun _ => by omega)
    (fun i => ks2_instance_vector d (p i)) ht (fun i => s (Fin.castAdd n i)) (fun i => s (Fin.natAdd n i))

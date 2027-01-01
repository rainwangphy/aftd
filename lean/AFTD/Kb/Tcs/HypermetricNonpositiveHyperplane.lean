import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosLorentzian

/-!
# hypermetric_nonpositive_hyperplane

Topic: combinatorics   Node: c3c99a9486fe

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Every entrywise positive real symmetric matrix P with at most one strictly positive eigenvalue admits a real vector u such that xᵀPx ≤ 0 whenever uᵀx = 0.
-/

open Matrix Finset in
theorem hypermetric_nonpositive_hyperplane {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : is_pos_lorentzian P) :
    ∃ u : I → ℝ, ∀ x : I → ℝ, u ⬝ᵥ x = 0 → x ⬝ᵥ P *ᵥ x ≤ 0 := by
  classical
  have h := hP.1
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  have sp : P = U * diagonal h.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h.spectral_theorem
  have nonpos (x : I → ℝ) (hx : ∀ i, 0 < h.eigenvalues i → (Uᵀ *ᵥ x) i = 0) :
      x ⬝ᵥ P *ᵥ x ≤ 0 := by
    rw [sp,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    unfold dotProduct
    refine sum_nonpos fun i _ => ?_
    rw [mulVec_diagonal]
    by_cases hi : 0 < h.eigenvalues i
    · rw [hx i hi, zero_mul]
    · rw [← mul_assoc, mul_comm _ (h.eigenvalues i), mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (mul_self_nonneg _)
  by_cases pos : ∃ i, 0 < h.eigenvalues i
  · obtain ⟨i,hi⟩ := pos
    refine ⟨Uᵀ i, fun x hx => nonpos x (fun j hj => ?_)⟩
    let e : I ≃ Fin (Fintype.card I) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have each : Subsingleton {k // 0 < h.eigenvalues₀ k} :=
      Fintype.card_le_one_iff_subsingleton.mp (hP.2.2 h)
    have eq : j = i := e.injective (congrArg Subtype.val (each.elim
      (⟨e j,hj⟩ : {k // 0 < h.eigenvalues₀ k}) ⟨e i,hi⟩))
    subst j
    exact hx
  · exact ⟨0,fun x _ => nonpos x fun i hi => (pos ⟨i,hi⟩).elim⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricNonpositiveHyperplane
import AFTD.Kb.Tcs.IsPosLorentzian

/-!
# hypermetric_schur_restriction

Topic: combinatorics   Node: cf6fe1eeb468

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For every positive Lorentzian matrix P and index a, the matrix with entries PₐᵢPₐⱼ − PₐₐPᵢⱼ is positive semidefinite.
-/

open Matrix Finset in
theorem hypermetric_schur_restriction {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : is_pos_lorentzian P) (a : I) :
    (Matrix.of fun i j => P a i * P a j - P a a * P i j).PosSemidef := by
  obtain ⟨u,hu⟩ := hypermetric_nonpositive_hyperplane P hP
  have sym (i j : I) : P j i = P i j := by simpa using hP.1.apply i j
  have pp := hP.2.1 a a
  let e : I → ℝ := Pi.single a 1
  have ue : u ⬝ᵥ e = u a := dotProduct_single_one _ _
  have eq (x : I → ℝ) : e ⬝ᵥ P *ᵥ x = P a ⬝ᵥ x := by
    rw [show e = Pi.single a 1 from rfl,single_dotProduct,one_mul]
    rfl
  have eq' (x : I → ℝ) : x ⬝ᵥ P *ᵥ e = P a ⬝ᵥ x := by
    rw [← eq x, ← dotProduct_transpose_mulVec, show Pᵀ = P by ext i j; exact sym i j]
  have ee : e ⬝ᵥ P *ᵥ e = P a a := by rw [eq]; exact dotProduct_single_one _ _
  have ua : u a ≠ 0 := by
    intro hz
    have c := hu e (ue.trans hz)
    rw [ee] at c
    exact pp.not_ge c
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, of_apply, sym i j]
    ring
  · have neg := hu (u a • x - (u ⬝ᵥ x) • e) (by
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,ue,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,eq',eq] at neg
    rw [show P a ⬝ᵥ e = P a a from dotProduct_single_one _ _] at neg
    have bound : P a a * (x ⬝ᵥ P *ᵥ x) ≤ (P a ⬝ᵥ x)^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ua)
      linarith only [mul_nonpos_of_nonneg_of_nonpos pp.le neg,
        sq_nonneg (u a * (P a ⬝ᵥ x) - (u ⬝ᵥ x) * P a a)]
    rw [show (Matrix.of fun i j => P a i * P a j - P a a * P i j) =
        vecMulVec (P a) (P a) - P a a • P by rfl]
    have vv : vecMulVec (P a) (P a) *ᵥ x = (P a ⬝ᵥ x) • P a := by
      ext i
      simp [mulVec,dotProduct,vecMulVec_apply,mul_sum,mul_left_comm,mul_comm]
    rw [star_trivial,sub_mulVec,vv,smul_mulVec,dotProduct_sub,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm x (P a),← sq]
    exact sub_nonneg.mpr bound

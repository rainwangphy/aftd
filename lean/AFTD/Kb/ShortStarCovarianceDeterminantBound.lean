import AFTD.Prelude
import AFTD.Kb.ShortStarCovarianceFactorBound
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# short_star_covariance_determinant_bound

Topic: linear algebra   Node: 71263381d173

Provenance: helper lemma. Fixed-type short-star fluctuation bound for arXiv:2612.00371v1, Conjecture 8.2.

For any finite real matrix Q whose Euclidean operator norm is at most one, and 0<q<2/3, the determinant of the symmetric block matrix with diagonal blocks I+q QQᵀ and I+q QᵀQ and off-diagonal blocks (1+q/2)Q and its transpose is positive and at most one.
-/

namespace ShortStarCovariance
noncomputable def block {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Q : Matrix I J ℝ) (q : ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks (1 + q • (Q * Q.transpose)) ((1+q/2) • Q)
    ((1+q/2) • Q.transpose) (1 + q • (Q.transpose * Q))
end ShortStarCovariance

open Matrix

private lemma short_star_covariance_determinant_bound_det_cfc_prod {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J ℝ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (cfc f B).det = ∏ i, f (hB.eigenvalues i) := by
  have h1 : (hB.eigenvectorUnitary : Matrix J J ℝ) * star (hB.eigenvectorUnitary : Matrix J J ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have h2 : (hB.eigenvectorUnitary : Matrix J J ℝ).det *
      (star (hB.eigenvectorUnitary : Matrix J J ℝ)).det = 1 := by
    rw [← det_mul, h1, det_one]
  rw [Matrix.IsHermitian.cfc_eq hB f]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [det_mul, det_mul]
  simp only [det_diagonal, Function.comp_apply]
  linear_combination (∏ x, f (hB.eigenvalues x)) * h2

theorem short_star_covariance_determinant_bound
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Q : Matrix I J ℝ) (q : ℝ) (hq0 : 0 < q) (hq2 : 3*q < 2)
    (hcontract : ∀ x : J → ℝ, (∑ i, (∑ j, Q i j * x j)^2) ≤ ∑ j, (x j)^2) :
    0 < (ShortStarCovariance.block Q q).det ∧
      (ShortStarCovariance.block Q q).det ≤ 1 := by
  set A : Matrix I I ℝ := 1 + q • (Q * Qᵀ) with hA
  set D : Matrix J J ℝ := 1 + q • (Qᵀ * Q) with hD
  set c : ℝ := 1 + q/2 with hc
  have hDdef : D = 1 + q • (Qᵀ * Q) := hD
  have hpA : A.PosDef := by
    rw [hA]
    have h : (Q * Qᵀ : Matrix I I ℝ).PosSemidef := by
      simpa using Matrix.posSemidef_self_mul_conjTranspose Q
    have h2 : (q • (Q * Qᵀ) : Matrix I I ℝ).PosSemidef := h.smul hq0.le
    simpa using Matrix.PosDef.one.add_posSemidef h2
  have hI : Invertible A := (Matrix.PosDef.isUnit hpA).invertible
  have hblock : ShortStarCovariance.block Q q = Matrix.fromBlocks A (c • Q) (c • Qᵀ) D := by
    rw [ShortStarCovariance.block, hA, hD, hc]
  have hAD : A.det = D.det := by
    rw [hA, hD]
    have h : (1 + q • (Q * Qᵀ) : Matrix I I ℝ) = 1 + Q * (q • Qᵀ) := by rw [Matrix.mul_smul]
    rw [h, Matrix.det_one_add_mul_comm, Matrix.smul_mul]
  have hDQ : D * Qᵀ = Qᵀ * A := by
    rw [hA, hD]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_assoc]
  have hDB : D * (Qᵀ * ⅟A * Q) = Qᵀ * Q := by
    have h1 : A * ⅟A = (1 : Matrix I I ℝ) := mul_invOf_self A
    calc D * (Qᵀ * ⅟A * Q) = (D * Qᵀ) * (⅟A * Q) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * A) * (⅟A * Q) := by rw [hDQ]
      _ = Qᵀ * (A * ⅟A) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (1 : Matrix I I ℝ) * Q := by rw [h1]
      _ = Qᵀ * Q := by rw [Matrix.mul_one]
  have hSchur : D - c • Qᵀ * ⅟A * (c • Q) = D - c^2 • (Qᵀ * ⅟A * Q) := by
    rw [smul_mul, smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hkey : (ShortStarCovariance.block Q q).det
      = (D * D - c^2 • (Qᵀ * Q)).det := by
    rw [hblock, Matrix.det_fromBlocks₁₁, hSchur, hAD, ← Matrix.det_mul, Matrix.mul_sub,
      Matrix.mul_smul, hDB]
  have hT : (Qᵀ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
  have heig_eq : ∀ i : J, hT.eigenvalues i
      = ∑ a, (∑ b, Q a b * (⇑(hT.eigenvectorBasis i)) b)^2 := by
    intro i
    rw [Matrix.IsHermitian.eigenvalues_eq]
    simp only [RCLike.re_to_real, star_trivial]
    have hmv : (Qᵀ * Q) *ᵥ (⇑(hT.eigenvectorBasis i))
        = Qᵀ *ᵥ (Q *ᵥ (⇑(hT.eigenvectorBasis i))) :=
      (Matrix.mulVec_mulVec (⇑(hT.eigenvectorBasis i)) Qᵀ Q).symm
    rw [hmv, Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct, Matrix.mulVec, sq]
  have heig0 : ∀ i, 0 ≤ hT.eigenvalues i := by
    intro i
    rw [heig_eq i]
    positivity
  have hnorm : ∀ i, ∑ b, ((⇑(hT.eigenvectorBasis i)) b)^2 = 1 := by
    intro i
    rw [← EuclideanSpace.real_norm_sq_eq, hT.eigenvectorBasis.orthonormal.1 i, one_pow]
  have heig1 : ∀ i, hT.eigenvalues i ≤ 1 := by
    intro i
    rw [heig_eq i]
    calc ∑ a, (∑ b, Q a b * (⇑(hT.eigenvectorBasis i)) b)^2
        ≤ ∑ b, ((⇑(hT.eigenvectorBasis i)) b)^2 := hcontract _
      _ = 1 := hnorm i
  have hdet_eq : (ShortStarCovariance.block Q q).det
      = ∏ i, ((1 + q * (hT.eigenvalues i))^2 - c^2 * (hT.eigenvalues i)) := by
    rw [hkey, hDdef]
    rw [show (1 + q • (Qᵀ * Q)) * (1 + q • (Qᵀ * Q)) - c^2 • (Qᵀ * Q)
        = cfc (fun x : ℝ => (1 + q*x)^2 - c^2*x) (Qᵀ * Q) from ?_]
    · exact short_star_covariance_determinant_bound_det_cfc_prod _ hT _
    · rw [cfc_sub (f := fun x : ℝ => (1 + q*x)^2) (g := fun x : ℝ => c^2*x) (Qᵀ * Q)]
      rw [cfc_pow (f := fun x : ℝ => 1 + q*x) (n := 2) (Qᵀ * Q)]
      rw [cfc_const_add (r := 1) (f := fun x : ℝ => q*x) (Qᵀ * Q)]
      rw [cfc_const_mul_id q (Qᵀ * Q)]
      rw [cfc_const_mul_id (c^2) (Qᵀ * Q)]
      simp [pow_two]
  have hfact : ∀ i : J, 0 < ((1 + q * (hT.eigenvalues i))^2 - c^2 * (hT.eigenvalues i)) ∧
      ((1 + q * (hT.eigenvalues i))^2 - c^2 * (hT.eigenvalues i)) ≤ 1 := by
    intro i
    have hs0 : 0 ≤ Real.sqrt (hT.eigenvalues i) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (hT.eigenvalues i) ≤ 1 := Real.sqrt_le_one.mpr (heig1 i)
    have htsq : (Real.sqrt (hT.eigenvalues i))^2 = hT.eigenvalues i :=
      Real.sq_sqrt (heig0 i)
    have h := short_star_covariance_factor_bound q (Real.sqrt (hT.eigenvalues i)) hq0 hq2 hs0 hs1
    rw [htsq, ← hc] at h
    exact h
  constructor
  · rw [hdet_eq]
    exact Finset.prod_pos fun i _ => (hfact i).1
  · rw [hdet_eq]
    exact Finset.prod_le_one (fun i _ => (hfact i).1.le) (fun i _ => (hfact i).2)

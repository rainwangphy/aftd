import AFTD.Prelude

/-!
# hypermetric_negative_mode

Topic: combinatorics   Node: a44814f54398

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Investigation of the sign criterion for full-rank stationary configurations. The new quadratic test is not asserted in the source.

Let C be positive definite on a finite index set, b real and bⱼ<0 for some j. There is a nonzero y and a real t<0 with diag(b) C y = t y.
-/

open Matrix Finset WithLp
open scoped MatrixOrder

theorem hypermetric_negative_mode {J : Type*} [Fintype J] [DecidableEq J]
    (C : Matrix J J ℝ) (hc : C.PosDef) (b : J → ℝ) (j : J) (neg : b j < 0) :
    ∃ (y : J → ℝ) (t : ℝ), t < 0 ∧ y ≠ 0 ∧ ∀ l, b l * (C *ᵥ y) l = t * y l := by
  obtain ⟨U,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.posSemidef.nonneg
  have hu : IsUnit U := isUnit_of_mul_isUnit_right (eq ▸ hc.isUnit : IsUnit (star U * U))
  let M := U * diagonal b * star U
  have sym : M.IsHermitian := by
    unfold M
    rw [star_eq_conjTranspose]
    exact isHermitian_mul_mul_conjTranspose U (isHermitian_diagonal b)
  have bad : ¬ M.PosSemidef := by
    intro h
    have h' : (diagonal b).PosSemidef := hu.posSemidef_star_right_conjugate_iff.mp h
    exact neg.not_ge (posSemidef_diagonal_iff.mp h' j)
  obtain ⟨i,hi⟩ : ∃ i, sym.eigenvalues i < 0 := by
    by_contra! h
    exact bad (sym.posSemidef_iff_eigenvalues_nonneg.mpr h)
  let v : J → ℝ := (sym.eigenvectorBasis i).ofLp
  have nv : v ≠ 0 := (ofLp_eq_zero 2).ne.2 (sym.eigenvectorBasis.orthonormal.ne_zero i)
  let t := sym.eigenvalues i
  let y := diagonal b *ᵥ (star U *ᵥ v)
  have uy : U *ᵥ y = t • v := by
    unfold y
    rw [mulVec_mulVec,mulVec_mulVec]
    exact sym.mulVec_eigenvectorBasis i
  have ny : y ≠ 0 := by
    intro h
    rw [h,mulVec_zero] at uy
    exact (smul_ne_zero hi.ne nv) uy.symm
  refine ⟨y,t,hi,ny,?_⟩
  have z : diagonal b *ᵥ (C *ᵥ y) = t • y := by
    rw [eq,← mulVec_mulVec,uy,mulVec_smul,mulVec_smul]
  intro l
  simpa only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun z l

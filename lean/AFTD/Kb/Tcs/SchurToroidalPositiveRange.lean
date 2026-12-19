import AFTD.Prelude

/-!
# schur_toroidal_positive_range

Topic: quantum   Node: e12808a52b99

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

The sum of positive real multiples of rank-one Hermitian outer products is positive semidefinite and has column space equal to the complex span of the underlying vectors.
-/

open Module Submodule Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate
set_option maxHeartbeats 2000000

theorem schur_toroidal_positive_range {n d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 < p i)
    (u : Fin d → Fin n → ℂ) :
    let C := ∑ i, (p i:ℂ) • vecMulVec (u i) (star (u i))
    C.PosSemidef ∧ LinearMap.range C.mulVecLin = span ℂ (Set.range u) := by
  classical
  intro C
  let q (i) : ℂ := (Real.sqrt (p i):ℂ)
  let A := Matrix.of fun x i => q i * u i x
  have gram : C = A * Aᴴ := by
    ext x y
    simp only [C,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,smul_eq_mul,
      Matrix.mul_apply,conjTranspose_apply,A,of_apply,Complex.star_def,map_mul,q,Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have sq : (Real.sqrt (p i):ℂ)^2 = p i := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (hp i).le]
    linear_combination -(u i x * conj (u i y))*sq
  rw [gram]
  refine ⟨posSemidef_self_mul_conjTranspose A,?_⟩
  have eq : LinearMap.range (A*Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · exact Matrix.rank_self_mul_conjTranspose A
  rw [eq,Matrix.range_mulVecLin]
  have col (i) : A.col i = q i • u i := rfl
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [col]
    exact smul_mem _ _ (subset_span (Set.mem_range_self i))
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have nz : q i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp i)).ne'
    apply ((span ℂ (Set.range A.col)).smul_mem_iff nz).mp
    rw [← col]
    exact subset_span (Set.mem_range_self i)

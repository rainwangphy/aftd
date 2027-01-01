import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal

/-!
# hypermetric_exponential_psd

Topic: combinatorics   Node: 27037ba602a0

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

If the matrix with entries rᵢ+rⱼ−Dᵢⱼ is positive semidefinite, then for every t ≥ 0 the entrywise exponential exp(−tDᵢⱼ) is positive semidefinite.
-/

open Matrix Finset Filter Topology in
theorem hypermetric_exponential_psd {I : Type*} [Fintype I] (D : Matrix I I ℝ)
    (r : I → ℝ) (h : (Matrix.of fun i j => r i + r j - D i j).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (Matrix.of fun i j => Real.exp (-t * D i j)).PosSemidef := by
  classical
  let M : Matrix I I ℝ := t • (Matrix.of fun i j => r i + r j - D i j)
  have hm : M.PosSemidef := h.smul ht
  have powers (n : ℕ) : (Matrix.of fun i j => M i j ^ n).PosSemidef := by
    induction n with
    | zero =>
      simpa [vecMulVec, Pi.star_def] using
        Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1:ℝ))
    | succ n ih =>
      exact ih.hadamard hm
  let series (n : ℕ) : Matrix I I ℝ := (n.factorial : ℝ)⁻¹ • (Matrix.of fun i j => M i j ^ n)
  have partsum (m : ℕ) : (∑ n ∈ range m, series n).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => (powers i).smul (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹))
  have lim (i j : I) : Tendsto (fun m => (∑ n ∈ range m, series n) i j) atTop
      (𝓝 (Real.exp (M i j))) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simpa only [series, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply,div_eq_inv_mul]
      using (NormedSpace.expSeries_div_summable (M i j)).hasSum.tendsto_sum_nat
  have hexp : (Matrix.of fun i j => Real.exp (M i j)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
    · ext i j
      have he : M j i = M i j := by simpa using hm.isHermitian.apply i j
      simp [he]
    · have l : Tendsto (fun m => star v ⬝ᵥ (∑ n ∈ range m, series n).mulVec v) atTop
          (𝓝 (star v ⬝ᵥ (Matrix.of fun i j => Real.exp (M i j)).mulVec v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
          (tendsto_finsetSum _ fun j _ => (lim i j).mul tendsto_const_nhds)
      exact ge_of_tendsto l (Eventually.of_forall fun m => (partsum m).dotProduct_mulVec_nonneg v)
  have outer := Matrix.posSemidef_vecMulVec_self_star (fun i => Real.exp (-t*r i))
  convert hexp.hadamard outer using 1 <;> try rfl
  ext i j
  simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    star_trivial,M, Matrix.smul_apply,smul_eq_mul,← Real.exp_add]
  congr 1
  ring

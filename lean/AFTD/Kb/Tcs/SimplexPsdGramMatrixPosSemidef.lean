import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# simplex_psd_gram_matrix_pos_semidef

Topic: combinatorics   Node: b259f566e5eb

Provenance: helper lemma. arXiv:2612.41028 Theorem 3

Let q ≥ 2 be an integer, and let E_F, β, k be real numbers with E_F ≥ 0 and β*k ≥ 0. Then the q × q real matrix M defined by M_{r,s} = E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q) is positive semidefinite.
-/

/-- The q × q simplex Gram lift matrix is positive semidefinite when E_F ≥ 0 and β*k ≥ 0. -/
theorem simplex_psd_gram_matrix_pos_semidef (q : ℕ) (hq : 2 ≤ q) (E_F β k : ℝ)
    (hE : 0 ≤ E_F) (hbk : 0 ≤ β * k) :
    let M : Matrix (Fin q) (Fin q) ℝ := fun r s =>
      E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((if r = s then (1 : ℝ) else 0) - 1 / (q : ℝ))
    M.PosSemidef := by
  intro M
  let qR : ℝ := q
  have hqRpos : (0 : ℝ) < qR := by
    dsimp [qR]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hq)
  have hqRne : qR ≠ 0 := ne_of_gt hqRpos
  let a : Fin q → ℝ := fun _ => 1
  let J : Matrix (Fin q) (Fin q) ℝ := Matrix.vecMulVec a (star a)
  have hJ : J.PosSemidef := by
    dsimp only [J]
    exact Matrix.posSemidef_vecMulVec_self_star a
  let B : Matrix (Fin q) (Fin q) ℝ := fun r s =>
    (if r = s then (1 : ℝ) else 0) - 1 / qR
  have hBmul : Matrix.conjTranspose B * B = B := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [B]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp [eq_comm]
    field_simp [hqRne]
    ring
  have hB : B.PosSemidef := by
    rw [← hBmul]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hMdecomp : M = (E_F / qR^2) • J + ((β * k) / qR) • B := by
    ext r s
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    dsimp only [M, J, B, a]
    simp only [Matrix.vecMulVec_apply, star_trivial]
    dsimp only [qR]
    ring
  rw [hMdecomp]
  have hc : 0 ≤ E_F / qR^2 := div_nonneg hE (sq_nonneg qR)
  have hd : 0 ≤ (β * k) / qR := div_nonneg hbk hqRpos.le
  exact (hJ.smul hc).add (hB.smul hd)

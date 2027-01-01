import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricSchurRestriction
import AFTD.Kb.Tcs.IsPosLorentzian
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal

/-!
# hypermetric_anchored_psd

Topic: combinatorics   Node: c046f819e88e

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For a positive Lorentzian matrix P, anchor a, and any map e from a finite set of sites, put Dᵢⱼ=2P(eᵢ,eⱼ)/(P(a,eᵢ)P(a,eⱼ)) except for diagonal entries outside N, which are set to zero. The matrix with entries 2/Pₐₐ−Dᵢⱼ is positive semidefinite.
-/

open Matrix in
theorem hypermetric_anchored_psd {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (P : Matrix I I ℝ) (hP : is_pos_lorentzian P)
    (a : I) (e : J → I) (N : Finset J) :
    let D : Matrix J J ℝ := Matrix.of fun i j =>
      if i = j ∧ i ∉ N then 0 else 2 * P (e i) (e j) / (P a (e i) * P a (e j))
    (Matrix.of fun i j => 1 / P a a + 1 / P a a - D i j).PosSemidef := by
  let H := (hypermetric_schur_restriction P hP a).submatrix e
  let v := fun i => (P a (e i))⁻¹
  have K := H.hadamard (Matrix.posSemidef_vecMulVec_self_star v)
  have hm := K.smul (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (hP.2.1 a a).le)
  let d : J → ℝ := fun i => if i ∈ N then 0 else 2 * P (e i) (e i) / (P a (e i))^2
  have hd : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr (by
    intro i
    have := hP.2.1 (e i) (e i)
    unfold d
    split <;> positivity)
  convert hm.add hd using 1 <;> try rfl
  ext i j
  simp only [Matrix.of_apply,Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,
    Matrix.hadamard_apply,Matrix.submatrix_apply,Matrix.vecMulVec_apply,
    star_trivial, v, diagonal_apply,d]
  have a0 := (hP.2.1 a a).ne'
  have ai := (hP.2.1 a (e i)).ne'
  have aj := (hP.2.1 a (e j)).ne'
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ N <;> simp [hi] <;> field_simp <;> ring
  · simp [hij]
    field_simp
    ring

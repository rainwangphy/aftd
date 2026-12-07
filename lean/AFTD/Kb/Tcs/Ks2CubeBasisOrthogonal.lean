import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisBoolToSignMulSelf
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.BooleanAnalysisSumChiSMulEq
import AFTD.Kb.Tcs.BooleanAnalysisBoolToSign

/-!
# ks2_cube_basis_orthogonal

Topic: np_completeness   Node: de929f26e163

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

The matrix of binary-cube characters divided by the square root of 2^k is orthogonal on both sides, and every entry has square 1/2^k. This reuses the knowledge-base completeness kernel for binary-cube characters.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_cube_basis (k : ℕ) : Matrix (BooleanAnalysis.BoolCube k) (Finset (Fin k)) ℝ :=
  fun x t => BooleanAnalysis.chiS t x / Real.sqrt ((2:ℝ)^k)

theorem ks2_cube_character_sq {k : ℕ} (t : Finset (Fin k)) (x : BooleanAnalysis.BoolCube k) :
    (BooleanAnalysis.chiS t x)^2 = 1 := by
  simp only [BooleanAnalysis.chiS, sq, ← prod_mul_distrib, BooleanAnalysis.boolToSign_mul_self, prod_const_one]

theorem ks2_cube_basis_orthogonal (k : ℕ) :
    ks2_cube_basis k * (ks2_cube_basis k).transpose = 1 ∧
    (ks2_cube_basis k).transpose * ks2_cube_basis k = 1 ∧
    ∀ x s, (ks2_cube_basis k x s)^2 = 1/(2:ℝ)^k := by
  have h : ks2_cube_basis k * (ks2_cube_basis k).transpose = 1 := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.transpose_apply,ks2_cube_basis,div_mul_div_comm,
      ← sum_div,← sq,Real.sq_sqrt (show (0:ℝ) ≤ 2^k by positivity), BooleanAnalysis.sum_chiS_mul_eq]
    by_cases he : x=y <;> simp [he, Matrix.one_apply]
  refine ⟨h,(Matrix.mul_eq_one_comm_of_card_eq (BooleanAnalysis.BoolCube k) (Finset (Fin k)) ℝ ?_).mp h,?_⟩
  · simp [BooleanAnalysis.BoolCube, Fintype.card_pi]
  · intro x s
    simp [ks2_cube_basis,div_pow,ks2_cube_character_sq,Real.sq_sqrt (show (0:ℝ) ≤ 2^k by positivity)]

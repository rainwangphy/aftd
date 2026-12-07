import AFTD.Prelude

/-!
# ks2_rect_block_columns

Topic: np_completeness   Node: 10033ba36f10

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

For a real matrix of orthonormal columns whose row projection is the diagonal indicator of a coordinate subset and whose supported squared entries are q, inserting arbitrary diagonal signs yields unit columns at all supported coordinates. The diagonal at each supported coordinate is q times the sum of the signs.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_signed_block {D T : Type*} [Fintype T] [DecidableEq T]
    (B : Matrix D T ℝ) (s : T → ℝ) : Matrix D D ℝ := B * Matrix.diagonal s * B.transpose

theorem ks2_signed_block_apply {D T : Type*} [Fintype T] [DecidableEq T]
    (B : Matrix D T ℝ) (s : T → ℝ) (i j : D) :
    ks2_signed_block B s i j = ∑ k, (B i k * s k) * B j k := by
  rw [ks2_signed_block, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem ks2_rect_block_columns {D T : Type*} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (S : Finset D) (B : Matrix D T ℝ) (hleft : B.transpose * B = 1)
    (hright : B * B.transpose = Matrix.diagonal (fun i => if i ∈ S then (1:ℝ) else 0))
    (q : ℝ) (hflat : ∀ j ∈ S, ∀ k, (B j k)^2 = q)
    (s : T → ℝ) (hs : ∀ k, (s k)^2=1) :
    ∀ j ∈ S, ks2_signed_block B s j j = q*∑ k,s k ∧
      ∑ i, (ks2_signed_block B s i j)^2 = 1 := by
  have hD : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simpa [← sq] using hs i
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  have hu : (ks2_signed_block B s).transpose * ks2_signed_block B s =
      Matrix.diagonal (fun i => if i ∈ S then (1:ℝ) else 0) := by
    simp only [ks2_signed_block,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose]
    calc
      _ = B * (Matrix.diagonal s * (B.transpose * B) * Matrix.diagonal s) * B.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hleft, Matrix.mul_one,hD,Matrix.mul_one,hright]
  intro j hj
  constructor
  · rw [ks2_signed_block_apply,mul_sum]
    exact sum_congr rfl fun k _ => by rw [← hflat j hj k]; ring
  · have hh := congrArg (fun Z : Matrix D D ℝ => Z j j) hu
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply_eq, if_pos hj,sq] using hh

import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricReciprocalPsd

/-!
# hypermetric_frame_reciprocal

Topic: combinatorics   Node: 52b5666bed5e

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

For a symmetric hollow A nonpositive on zero-sum vectors and a real L whose columns each sum to one, suppose D=LᵀAL is strictly positive entrywise. The matrix of entrywise reciprocals of D, with doubled diagonal, is positive definite.
-/

open Matrix Finset in
theorem hypermetric_frame_reciprocal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (L : Matrix I J ℝ)
    (sym : Aᵀ = A) (i : I) (aa : A i i = 0)
    (ha : ∀ u : I → ℝ, (∑ k, u k) = 0 → u ⬝ᵥ A *ᵥ u ≤ 0)
    (mass : ∀ j, ∑ k, L k j = 1)
    (D : Matrix J J ℝ) (hd : ∀ j l, Lᵀ j ⬝ᵥ A *ᵥ Lᵀ l = D j l)
    (pos : ∀ j l, 0 < D j l) :
    (of fun j l => (if j = l then 2 else 1) * (D j l)⁻¹).PosDef := by
  let r := fun j => A i ⬝ᵥ Lᵀ j
  let e : I → ℝ := Pi.single i 1
  let V : Matrix I J ℝ := of fun k j => L k j - e k
  have ve (j) : Vᵀ j = Lᵀ j - e := rfl
  have single (v : I → ℝ) : e ⬝ᵥ v = v i := by simp [e]
  have pair (x y : I → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,dotProduct_comm]
  have h (j l) : Vᵀ j ⬝ᵥ A *ᵥ Vᵀ l = -(r j + r l - D j l) := by
    rw [ve,ve,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hd,
        pair (Lᵀ j) e,single,single,single]
    have a : (A *ᵥ e) i = 0 := by
      unfold e
      rw [mulVec_single_one]; exact aa
    rw [a]
    change D j l - r j - (r l - 0) = _
    ring
  have hh : (of fun j l => r j + r l - D j l).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
    · ext j l
      have ds : D l j = D j l := by rw [← hd,← hd,pair]
      simp [ds,add_comm]
    · have vs : ∑ k, (V *ᵥ v) k = 0 := by
        simp only [mulVec,dotProduct,V,of_apply]
        rw [sum_comm]
        simp only [← sum_mul,sum_sub_distrib,mass]
        simp [e]
      have eq : Vᵀ * A * V = -(of fun j l => r j + r l - D j l) := by
        ext j l
        rw [Matrix.mul_assoc]
        exact h j l
      have z := ha _ vs
      rw [dotProduct_comm,← dotProduct_transpose_mulVec V v (A *ᵥ V *ᵥ v)] at z
      rw [mulVec_mulVec,mulVec_mulVec,eq,neg_mulVec,dotProduct_neg,neg_nonpos] at z
      simpa using z
  have h1 := hypermetric_reciprocal_psd D r hh pos
  have h2 : (diagonal fun j => (D j j)⁻¹).PosDef :=
    posDef_diagonal_iff.mpr fun j => inv_pos.mpr (pos j j)
  convert h2.add_posSemidef h1 using 1
  ext j l
  by_cases e : j = l
  · subst l; simp [two_mul]
  · simp [e]

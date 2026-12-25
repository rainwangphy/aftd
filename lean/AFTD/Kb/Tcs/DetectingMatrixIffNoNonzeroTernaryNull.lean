import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryVectorSubIsTernary
import AFTD.Kb.Tcs.TernaryVectorDecompExists

/-!
# detecting_matrix_iff_no_nonzero_ternary_null

Topic: combinatorics   Node: 07fcd3886b32

Provenance: helper lemma. arXiv:2612.39091 Lemma 2.1

For an integer matrix W with column index type n and row index type m, where n is a finite type, the map x ↦ W x is injective on the set of binary vectors in {0, 1}^n (for all binary x, y : n → ℤ, W x = W y implies x = y) if and only if every ternary vector z : n → ℤ with components in {-1, 0, 1} and W z = 0 satisfies z = 0.
-/

/-- A matrix is detecting if and only if it has no nonzero ternary null vector. -/
lemma detecting_matrix_iff_no_nonzero_ternary_null {m n : Type*} [Fintype n] (W : Matrix m n ℤ) :
    (∀ x y : n → ℤ, (∀ j, x j = 0 ∨ x j = 1) → (∀ j, y j = 0 ∨ y j = 1) →
      Matrix.mulVec W x = Matrix.mulVec W y → x = y) ↔
    (∀ z : n → ℤ, (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) →
      Matrix.mulVec W z = 0 → z = 0) := by
  constructor
  · intro h z hz hzW
    let x : n → ℤ := fun j => if z j = 1 then 1 else 0
    let y : n → ℤ := fun j => if z j = -1 then 1 else 0
    have hx : ∀ j, x j = 0 ∨ x j = 1 := by
      intro j
      dsimp [x]
      split_ifs <;> tauto
    have hy : ∀ j, y j = 0 ∨ y j = 1 := by
      intro j
      dsimp [y]
      split_ifs <;> tauto
    have hsub : x - y = z := by
      ext j
      simp only [Pi.sub_apply, x, y]
      rcases hz j with h1 | h1 | h1 <;> { rw [h1]; norm_num }
    have hWxy : Matrix.mulVec W x = Matrix.mulVec W y := by
      have : Matrix.mulVec W x - Matrix.mulVec W y = Matrix.mulVec W (x - y) := by
        rw [Matrix.mulVec_sub]
      rw [hsub, hzW] at this
      exact sub_eq_zero.mp this
    have hxy : x = y := h x y hx hy hWxy
    rw [← hsub, hxy, sub_self]
  · intro h x y hx hy hWxy
    let z := x - y
    have hz : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1 := by
      intro j
      simp only [z, Pi.sub_apply]
      rcases hx j with hx0 | hx1 <;> rcases hy j with hy0 | hy1 <;> omega
    have hzW : Matrix.mulVec W z = 0 := by
      simp only [z, Matrix.mulVec_sub, hWxy, sub_self]
    have hz0 : z = 0 := h z hz hzW
    exact sub_eq_zero.mp hz0

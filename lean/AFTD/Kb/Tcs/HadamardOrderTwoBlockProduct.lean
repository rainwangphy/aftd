import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsHadamardMatrix
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hadamard_order_two_block_product

Topic: combinatorics   Node: dcebb928e88c

Provenance: formalization of a published result. Source: arXiv:2612.25699 Sec. 7

For every 2x2 integer matrix M satisfying IsHadamardMatrix M, the product of its four entries M 0 0 * M 0 1 * M 1 0 * M 1 1 is equal to -1.
-/

/-- The product of all four entries of any 2x2 real Hadamard matrix is -1. -/
theorem hadamard_order_two_block_product (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : IsHadamardMatrix M) : M 0 0 * M 0 1 * M 1 0 * M 1 1 = -1 := by
  have h := congr_fun (congr_fun hM.2 0) 1
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h
  have hb := hM.1 0 1
  have hd := hM.1 1 1
  generalize M 0 0 = a at h ⊢
  generalize M 0 1 = b at h hb ⊢
  generalize M 1 0 = c at h ⊢
  generalize M 1 1 = d at h hd ⊢
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> nlinarith

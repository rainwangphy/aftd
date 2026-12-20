import AFTD.Prelude
import AFTD.Kb.Tcs.HadamardOrderTwoBlockProduct
import AFTD.Kb.Tcs.IsHadamardMatrix

/-!
# hadamard_pairing_block_product

Topic: combinatorics   Node: 643fd7cf58e5

Provenance: formalization of a published result. Source: arXiv:2612.25699 Sec. 7

For any matrix H of order 2k with row and column pairings er : Fin k × Fin 2 ≃ Fin (2 * k) and ec : Fin k × Fin 2 ≃ Fin (2 * k) into 2x2 Hadamard blocks, the product of entries of each 2x2 submatrix H[er(i, ·), ec(j, ·)] is equal to -1.
-/

/-- In any Hadamard pairing of an order 2k matrix, every 2x2 block has product of entries equal to -1. -/
theorem hadamard_pairing_block_product (k : ℕ) (H : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ) (er : Fin k × Fin 2 ≃ Fin (2 * k)) (ec : Fin k × Fin 2 ≃ Fin (2 * k)) (hp : ∀ i j : Fin k, IsHadamardMatrix (fun a b => H (er (i, a)) (ec (j, b)))) (i j : Fin k) : H (er (i, 0)) (ec (j, 0)) * H (er (i, 0)) (ec (j, 1)) * H (er (i, 1)) (ec (j, 0)) * H (er (i, 1)) (ec (j, 1)) = -1 := by
  exact hadamard_order_two_block_product (fun a b : Fin 2 => H (er (i, a)) (ec (j, b))) (hp i j)

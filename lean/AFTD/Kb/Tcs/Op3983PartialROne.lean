import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixRowSubsetCols

/-!
# op_3983_partial_r_one

Topic: combinatorics   Node: 16b7b8d482e5

Provenance: formalization of a published result. Source: arXiv:2612.29378 Proof of the Weighted Permanent Conjecture

For any positive integer n and any prime p > 1, any 1 × n matrix A over a field K of characteristic p satisfying the condition that its nonzero column count is at least 1 has an injective column map c : Fin 1 → Fin n such that the permanent of the 1 × 1 submatrix A.submatrix id c is nonzero.
-/

/-- The r=1 case of OP-3983: a 1-by-n matrix with at least one nonzero entry has a 1-by-1 submatrix with nonzero permanent. -/
theorem op_3983_partial_r_one (n p : ℕ) [Fact (Nat.Prime p)] (hp : 1 < p) (hn : 1 ≤ n)
    (K : Type*) [Field K] [CharP K p]
    (A : Matrix (Fin 1) (Fin n) K)
    (hA : ∀ S : Finset (Fin 1), S.Nonempty → 2 * S.card - 1 ≤ (matrix_row_subset_cols A S).card) :
    ∃ c : Fin 1 → Fin n, Function.Injective c ∧ (A.submatrix id c).permanent ≠ 0 := by
  have hS : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hcard := hA Finset.univ hS
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hnonempty : (matrix_row_subset_cols A Finset.univ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty] at hcard
    omega
  rcases hnonempty with ⟨j, hj⟩
  simp [matrix_row_subset_cols] at hj
  refine ⟨fun _ => j, fun x y _ => Subsingleton.elim x y, ?_⟩
  simp [Matrix.permanent, Matrix.submatrix, hj]

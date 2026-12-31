import AFTD.Prelude
import AFTD.Kb.Tcs.EntrywiseProductSymmetrizedEntry
import AFTD.Kb.Tcs.PosSemidefSumEntriesNonneg
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# block_posSemidef_symmetrized_entrywise_product

Topic: combinatorics   Node: c11dfe8de1ad

Provenance: formalization of a published result. Source: arXiv:2612.45635 MaxCut in H-free graphs and Chowla's cosine problem, Lemma 4.1

For any natural number n and any real n by n matrices X, U, V, if the 2n by 2n block matrix with blocks X, U, Uᵀ, V is positive semidefinite, then the entrywise product matrix X ⊙ X ⊙ V + 2 • (X ⊙ U ⊙ Uᵀ) is positive semidefinite, and the sum over all i and j from 1 to n of (X i j)^2 * V i j + 2 * X i j * U i j * U j i is nonnegative.
-/

open Matrix
open BigOperators

private lemma block_posSemidef_symmetrized_entrywise_product_sum_triple_mul (m : ℕ) (f g h : Fin m → ℝ) :
    (∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m, f k * g l * h r)
      = (∑ k, f k) * (∑ l, g l) * (∑ r, h r) := by
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]

private lemma block_posSemidef_symmetrized_entrywise_product_sum_triple_products (m : ℕ)
    (a1 a2 b1 b2 c1 c2 : Fin m → ℝ) :
    (∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
      (a1 k * b1 l * c1 r) * (a2 k * b2 l * c2 r))
      = (∑ k, a1 k * a2 k) * (∑ l, b1 l * b2 l) * (∑ r, c1 r * c2 r) := by
  simp_rw [show ∀ (k : Fin m) (l : Fin m) (r : Fin m),
      (a1 k * b1 l * c1 r) * (a2 k * b2 l * c2 r)
        = (a1 k * a2 k) * (b1 l * b2 l) * (c1 r * c2 r) by
    intros; ring]
  exact block_posSemidef_symmetrized_entrywise_product_sum_triple_mul m
    (fun k => a1 k * a2 k) (fun l => b1 l * b2 l) (fun r => c1 r * c2 r)

open Matrix in
open BigOperators in
/-- A block positive semidefinite matrix yields a positive semidefinite symmetrized entrywise product with nonnegative total sum. -/
theorem block_posSemidef_symmetrized_entrywise_product (n : ℕ) (X U V : Matrix (Fin n) (Fin n) ℝ)
    (h : (fromBlocks X U Uᵀ V).PosSemidef) :
    (X ⊙ X ⊙ V + (2 : ℝ) • (X ⊙ U ⊙ Uᵀ)).PosSemidef ∧
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, (X i j ^ 2 * V i j + 2 * X i j * U i j * U j i) := by
  classical
  rcases (Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h) with ⟨m, v, hv⟩
  let a : Fin m → Fin n → ℝ := fun k i => v k (Sum.inl i)
  let b : Fin m → Fin n → ℝ := fun k i => v k (Sum.inr i)
  have hX (i j : Fin n) : X i j = ∑ k : Fin m, a k i * a k j := by
    have h' := congrFun (congrFun hv (Sum.inl i)) (Sum.inl j)
    simpa [a, Matrix.fromBlocks_apply₁₁, Matrix.sum_apply, Matrix.vecMulVec, star_trivial] using h'
  have hU (i j : Fin n) : U i j = ∑ k : Fin m, a k i * b k j := by
    have h' := congrFun (congrFun hv (Sum.inl i)) (Sum.inr j)
    simpa [a, b, Matrix.fromBlocks_apply₁₂, Matrix.sum_apply, Matrix.vecMulVec, star_trivial] using h'
  have hUt (i j : Fin n) : (Uᵀ) i j = ∑ k : Fin m, b k i * a k j := by
    have h' := congrFun (congrFun hv (Sum.inr i)) (Sum.inl j)
    simpa [a, b, Matrix.fromBlocks_apply₂₁, Matrix.sum_apply, Matrix.vecMulVec, star_trivial] using h'
  have hV (i j : Fin n) : V i j = ∑ k : Fin m, b k i * b k j := by
    have h' := congrFun (congrFun hv (Sum.inr i)) (Sum.inr j)
    simpa [a, b, Matrix.fromBlocks_apply₂₂, Matrix.sum_apply, Matrix.vecMulVec, star_trivial] using h'
  let z : Fin n → (Fin m × Fin m × Fin m) → ℝ :=
    fun i c =>
      let k := c.1; let l := c.2.1; let r := c.2.2
      a k i * a l i * b r i + a k i * b l i * a r i + b k i * a l i * a r i
  let B : Matrix (Fin n) (Fin m × Fin m × Fin m) ℝ := fun i c => z i c
  have hGentry (i j : Fin n) :
      (B * Bᵀ) i j = 3 * (X i j ^ 2 * V i j + 2 * X i j * U i j * U j i) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [B, z]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [add_mul, mul_add]
    simp_rw [Finset.sum_add_distrib]
    simp_rw [block_posSemidef_symmetrized_entrywise_product_sum_triple_products]
    simp_rw [(hX i j).symm, (hU i j).symm, (hV i j).symm, (hUt i j).symm]
    simp only [Matrix.transpose_apply]
    ring
  have hGram : (B * Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (Bᵀ)
  have hEq :
      X ⊙ X ⊙ V + (2 : ℝ) • (X ⊙ U ⊙ Uᵀ) = (1 / 3 : ℝ) • (B * Bᵀ) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, entrywise_product_symmetrized_entry]
    rw [hGentry i j]
    ring
  have hPSD : (X ⊙ X ⊙ V + (2 : ℝ) • (X ⊙ U ⊙ Uᵀ)).PosSemidef := by
    rw [hEq]
    exact hGram.smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine ⟨hPSD, ?_⟩
  have hSum := posSemidef_sum_entries_nonneg
    (X ⊙ X ⊙ V + (2 : ℝ) • (X ⊙ U ⊙ Uᵀ)) hPSD
  simpa only [entrywise_product_symmetrized_entry] using hSum

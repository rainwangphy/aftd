import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricTwoBlockCnd
import AFTD.Kb.Tcs.HypermetricTwoBlockInverse

/-!
# hypermetric_stationary_test_failure

Topic: combinatorics   Node: 18576be5fb90

Provenance: helper lemma. OP-4383 campaign, exact obstruction to extending hypermetric_stationary_coordinates_test without its inverse diagonal assumption by deriving that assumption from the other hypotheses. The sign conclusion itself holds on this example.

For the specified rational arrays A,B,X,L on five positive and four negative sites, the full stationary coordinate hypotheses and positive semidefiniteness of the reciprocal of B hold, and L is entrywise nonnegative. No solution of Cy=e₂ for Cⱼₗ=1/Bⱼₗ satisfies 4y₂≥6B₂₂. For d=(−1,0,2/3,2/3,2/3) and r=Ad, the entries of d sum to one, dᵀr=0, r is strictly positive and 1−r₀ ∑ⱼ L₀ⱼ/(∑ᵢ Lᵢⱼrᵢ)=−1/3.
-/

open Finset in
theorem hypermetric_stationary_test_failure :
    let A : Fin 5 → Fin 5 → ℝ := ![![0,1/2,1,1,1],![1/2,0,1,1,1],![1,1,0,3/2,3/2],![1,1,3/2,0,3/2],![1,1,3/2,3/2,0]]
    let B : Fin 4 → Fin 4 → ℝ := ![![9/32,9/16,1,3/4],![9/16,9/32,1,3/4],![1,1,1/2,1],![3/4,3/4,1,3/8]]
    let X : Fin 5 → Fin 4 → ℝ := ![![1/2,1/2,1,1/2],![3/8,3/8,1,3/4],![1,1,1,1],![1,1,1,1],![1,1,1,1]]
    let L : Fin 5 → Fin 4 → ℝ := ![![1/4,1/4,0,1/2],![1/2,1/2,0,0],![1/12,1/12,1/3,1/6],![1/12,1/12,1/3,1/6],![1/12,1/12,1/3,1/6]]
    (∀ i k, i ≠ k → 0 < A i k) ∧ (∀ j l, 0 < B j l) ∧ (∀ i j, 0 < X i j) ∧
    (∀ i, A i i = 0) ∧ (∀ i k, A i k = A k i) ∧ (∀ j l, B j l = B l j) ∧
    (∀ v : Fin 5 → ℝ, v ≠ 0 → (∑ i, v i) = 0 → (∑ i, ∑ k, v i * v k * A i k) < 0) ∧
    (∀ j, ∑ i, L i j = 1) ∧
    (∀ i j, ∑ k, A i k * L k j = X i j) ∧
    (∀ i j, ∑ l, L i l / B j l = 1 / X i j) ∧
    (∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1) ∧
    (∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1) ∧
    (Matrix.of fun j l => (B j l)⁻¹).PosSemidef ∧ (∀ i j, 0 ≤ L i j) ∧
    (¬∃ y : Fin 4 → ℝ, (∀ k, (∑ l, y l / B k l) = if k = 2 then 1 else 0) ∧
      3 * (2 * B 2 2) ≤ 4 * y 2) ∧
    let d : Fin 5 → ℝ := ![-1,0,2/3,2/3,2/3]
    let r := fun i => ∑ k, A i k * d k
    (∑ i, d i) = 1 ∧ (∑ i, d i * r i) = 0 ∧ (∀ i, 0 < r i) ∧
    1 - r 0 * (∑ j, L 0 j / (∑ i, L i j * r i)) = -1/3 := by
  intro A B X L
  refine ⟨?_,?_,?_,?_,?_,?_,hypermetric_two_block_cnd,?_,?_,?_,?_,?_,
    hypermetric_two_block_inverse.1,?_,?_,?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [A]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [B]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X]
  · intro i
    fin_cases i <;> norm_num [A]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [A]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [B]
  · intro j
    fin_cases j <;> norm_num [L,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,L,X,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B,L,X,Fin.sum_univ_succ]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [A,L,X,Fin.sum_univ_succ]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [B,L,X,Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L]
  · rintro ⟨y,hy,h⟩
    exact (hypermetric_two_block_inverse.2 y hy).2.not_ge h
  · intro d r
    norm_num [A,L,r,d,Fin.sum_univ_succ,Fin.forall_fin_succ]

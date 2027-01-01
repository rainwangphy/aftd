import AFTD.Prelude

/-!
# hypermetric_weak_stationary_failure

Topic: combinatorics   Node: b52210dd2ac8

Provenance: original. Related work: OP-4383, arXiv:2612.38194 §4. Obstruction to relaxing strict conditional negativity in the proposed stationary sign criterion. The paper bounds the ratio but does not assert this sign.

There exist real arrays A of size 5×5, B of size 4×4, X and L each of size 5×4, indexed starting at 0, with the following properties. A is symmetric with zero diagonal and strictly positive off-diagonals. B is symmetric with all entries strictly positive. X has strictly positive entries. For every real vector v of length 5 with sum zero, vᵀAv≤0. There is a nonzero real vector of length 5 with sum zero in the kernel of A. All columns of L sum to one. For every i,j we have ∑ₖ Aᵢₖ Lₖⱼ=Xᵢⱼ and ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ. For every i≠k we have Aᵢₖ ∑ⱼ Lₖⱼ/Xᵢⱼ=1. For every j,l the value (∑ᵢ Xᵢⱼ Lᵢₗ)/Bⱼₗ equals 2 when j=l and 1 otherwise. Finally L₀₂<0.
-/

open Finset in
theorem hypermetric_weak_stationary_failure :
    ∃ (A : Fin 5 → Fin 5 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
      (X L : Fin 5 → Fin 4 → ℝ),
      (∀ i k, i ≠ k → 0 < A i k) ∧ (∀ j l, 0 < B j l) ∧ (∀ i j, 0 < X i j) ∧
      (∀ i, A i i = 0) ∧ (∀ i k, A i k = A k i) ∧ (∀ j l, B j l = B l j) ∧
      (∀ v : Fin 5 → ℝ, (∑ i, v i) = 0 → (∑ i, ∑ k, v i * v k * A i k) ≤ 0) ∧
      (∃ v : Fin 5 → ℝ, v ≠ 0 ∧ (∑ i, v i) = 0 ∧ ∀ i, ∑ k, A i k * v k = 0) ∧
      (∀ j, ∑ i, L i j = 1) ∧
      (∀ i j, ∑ k, A i k * L k j = X i j) ∧
      (∀ i j, ∑ l, L i l / B j l = 1 / X i j) ∧
      (∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1) ∧
      (∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1) ∧
      L 0 2 < 0 := by
  let t : ℝ := Real.sqrt 3 / 3
  have t2 : t^2 = 1/3 := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hpos : 0 < t := by unfold t; positivity
  have th : 1/2 < t := by nlinarith
  have tu : t < 1 := by nlinarith
  let A : Fin 5 → Fin 5 → ℝ :=
    ![![0,2,1,1,1],![2,0,1,1,1],![1,1,0,3/2,3/2],
      ![1,1,3/2,0,3/2],![1,1,3/2,3/2,0]]
  let B : Fin 4 → Fin 4 → ℝ :=
    ![![1/3,2/3,4/3,4/3],![2/3,1/3,4/3,4/3],![4/3,4/3,1/3,2/3],![4/3,4/3,2/3,1/3]]
  let X : Fin 5 → Fin 4 → ℝ :=
    ![![1-t,1-t,1+t,1+t],![1+t,1+t,1-t,1-t],
      ![1,1,1,1],![1,1,1,1],![1,1,1,1]]
  let L : Fin 5 → Fin 4 → ℝ :=
    ![![1/4+t/2,1/4+t/2,1/4-t/2,1/4-t/2],
      ![1/4-t/2,1/4-t/2,1/4+t/2,1/4+t/2],
      ![1/6,1/6,1/6,1/6],![1/6,1/6,1/6,1/6],![1/6,1/6,1/6,1/6]]
  have dm : (1-t)⁻¹ = 3*(1+t)/2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  have dp : (1+t)⁻¹ = 3*(1-t)/2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  refine ⟨A,B,X,L,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [A]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [B]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X] <;> linarith
  · intro i
    fin_cases i <;> norm_num [A]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [A]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [B]
  · intro v hv
    have decomp :
        (∑ i, ∑ k, v i * v k * A i k) =
        (∑ i, v i)^2 - (v 0 - v 1)^2 -
        ((v 2 - v 3)^2 + (v 3 - v 4)^2 + (v 4 - v 2)^2)/2 := by
      norm_num [A, Fin.sum_univ_succ]
      rw [show (Fin.succ (2 : Fin 4)) = 3 from rfl,show (Fin.succ (Fin.succ (2 : Fin 3))) = 4 from rfl]
      ring
    rw [decomp,hv]
    nlinarith only [sq_nonneg (v 0-v 1),sq_nonneg (v 2-v 3),
      sq_nonneg (v 3-v 4),sq_nonneg (v 4-v 2)]
  · refine ⟨![-3,-3,2,2,2],?_,?_,?_⟩
    · intro h
      have a := congrFun h 0
      norm_num at a
    · norm_num [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [A,Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [L,Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,L,X,Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L,B,X,Fin.sum_univ_succ,one_div,dm,dp] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try contradiction
    all_goals norm_num [A,L,X,Fin.sum_univ_succ,div_eq_mul_inv,dm,dp] <;>
      nlinarith only [t2]
  · intro j l
    fin_cases j <;> fin_cases l <;> norm_num [X,L,B,Fin.sum_univ_succ] <;>
      nlinarith only [t2]
  · change 1/4-t/2 < 0
    linarith

import AFTD.Prelude

/-!
# hypermetric_facet_defect_failure

Topic: combinatorics   Node: af1f3d34c9d0

Provenance: original. Related work: OP-4383, arXiv:2612.38194 §4. Investigation of the sign criterion for full-rank stationary configurations. The new quadratic test is not asserted in the source.

There exist arrays for s=4 with the following properties. Take real arrays A on Fin (s+1) squared, B on Fin s squared, X and L on Fin (s+1) × Fin s. Suppose A is symmetric with zero diagonal and positive off-diagonals, strictly negative as a quadratic form on nonzero zero-sum vectors, B is symmetric and strictly positive entrywise, and X is strictly positive entrywise. Assume the columns of L sum to 1, AL=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 for i≠k, and (XᵀL)ⱼₗ/Bⱼₗ=1+δⱼₗ. All entries of L are nonnegative and Xᵢ₂=1 for every i. With 4 as pole, there is h with h₄=0, sum 3/4 and ∑ₖ Aᵢₖ hₖ/(A₄ᵢ A₄ₖ)=1 for i≠4, taking 0/0=0. Put Tᵢⱼ=A₄ᵢ Lᵢⱼ/X₄ⱼ, H=I−TᵀT and Kⱼₗ=X₄ⱼ X₄ₗ/((3/4)Bⱼₗ). Then H₂₂=2/3, (HKH)₂₂=8/9 and (KHK)₀₂=1/2. For Gᵢₖ=1−Aᵢₖ and vⱼ=L₄ⱼ−∑ᵢ Lᵢ₂ Lᵢⱼ we also have (G(I−LLᵀ)G)₀₄=1/4 and ∑ⱼₗ vⱼvₗ/Bⱼₗ=4/3.
-/

set_option maxHeartbeats 2800000

open Finset in
theorem hypermetric_facet_defect_failure :
    ∃ (A : Fin 5 → Fin 5 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
      (X L : Fin 5 → Fin 4 → ℝ),
      (∀ i k, i ≠ k → 0 < A i k) ∧ (∀ j l, 0 < B j l) ∧ (∀ i j, 0 < X i j) ∧
      (∀ i, A i i = 0) ∧ (∀ i k, A i k = A k i) ∧ (∀ j l, B j l = B l j) ∧
      (∀ v : Fin 5 → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
        (∑ i, ∑ k, v i * v k * A i k) < 0) ∧
      (∀ j, ∑ i, L i j = 1) ∧
      (∀ i j, ∑ k, A i k * L k j = X i j) ∧
      (∀ i j, ∑ l, L i l / B j l = 1 / X i j) ∧
      (∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1) ∧
      (∀ j l, (∑ i, X i j * L i l) / B j l = if j=l then 2 else 1) ∧
      (∀ i j, 0 ≤ L i j) ∧ (∀ i, X i 2 = 1) ∧
      (∃ h : Fin 5 → ℝ, h 4 = 0 ∧ (∑ k, h k) = 3/4 ∧
        ∀ i, i ≠ 4 → ∑ k, A i k / (A 4 i * A 4 k) * h k = 1) ∧
      (let T := fun i j => A 4 i * L i j / X 4 j
       let H := fun j l => (if j=l then 1 else 0) - ∑ i, T i j * T i l
       let K := fun j l => X 4 j * X 4 l / (3/4 * B j l)
       let G := fun i k => 1 - A i k
       let v := fun j => L 4 j - ∑ i, L i 2 * L i j
       H 2 2 = 2/3 ∧
       (∑ j, ∑ l, H 2 j * K j l * H l 2) = 8/9 ∧
       (∑ j, ∑ l, K 0 j * H j l * K l 2) = 1/2 ∧
       (∑ i, G 0 i * G i 4) - (∑ j, (∑ i, G 0 i * L i j) * (∑ i, G 4 i * L i j)) = 1/4 ∧
       (∑ j, ∑ l, v j * v l / B j l) = 4/3) := by
  let A : Fin 5 → Fin 5 → ℝ := ![![0,1,1,1,1/2], ![1,0,3/2,3/2,1],
    ![1,3/2,0,3/2,1], ![1,3/2,3/2,0,1], ![1/2,1,1,1,0]]
  let L : Fin 5 → Fin 4 → ℝ := ![![1/2,1/4,0,1/4], ![1/6,1/12,1/3,1/12],
    ![1/6,1/12,1/3,1/12], ![1/6,1/12,1/3,1/12], ![0,1/2,0,1/2]]
  let B : Fin 4 → Fin 4 → ℝ := ![![3/8,3/4,1,3/4], ![3/4,9/32,1,9/16],
    ![1,1,1/2,1], ![3/4,9/16,1,9/32]]
  let X : Fin 5 → Fin 4 → ℝ := ![![1/2,1/2,1,1/2], ![1,1,1,1],
    ![1,1,1,1], ![1,1,1,1], ![3/4,3/8,1,3/8]]
  have strict (v : Fin 5 → ℝ) (ne : v ≠ 0) (hv : (∑ i, v i) = 0) :
      (∑ i, ∑ k, v i * v k * A i k) < 0 := by
    have id : (∑ i, ∑ k, v i * v k * A i k) = (∑ i, v i)^2 -
        ((v 0+v 4)^2+(v 0)^2+(v 4)^2+(v 1-v 2)^2+(v 2-v 3)^2+(v 3-v 1)^2)/2 := by
      norm_num [A,Fin.sum_univ_succ]
      ring_nf <;> simp only [show (2 : Fin 4).succ = 3 from rfl,show (3 : Fin 4).succ = 4 from rfl,show (2 : Fin 3).succ = 3 from rfl] <;> ring
    rw [id,hv]
    by_contra! bad
    have zero : v 0 = 0 ∧ v 4 = 0 ∧ v 1 - v 2 = 0 ∧ v 2 - v 3 = 0 := by
      repeat' apply And.intro
      all_goals apply sq_eq_zero_iff.mp
      all_goals linarith only [bad,sq_nonneg (v 0+v 4),sq_nonneg (v 0),sq_nonneg (v 4),
        sq_nonneg (v 1-v 2),sq_nonneg (v 2-v 3),sq_nonneg (v 3-v 1)]
    apply ne
    norm_num [Fin.sum_univ_succ] at hv
    ext i
    change v 0 + (v 1 + (v 2 + (v 3 + v 4))) = 0 at hv
    obtain ⟨h0,h4,h12,h23⟩ := zero
    have h1 : v 1 = 0 := by linarith
    have h2 : v 2 = 0 := by linarith
    have h3 : v 3 = 0 := by linarith
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
  have pr21 {α : Type} (x : α) (g : Fin 1 → α) : Matrix.vecCons x g 1 = g 0 := rfl
  have pr31 {α : Type} (x : α) (g : Fin 2 → α) : Matrix.vecCons x g 1 = g 0 := rfl
  have pr32 {α : Type} (x : α) (g : Fin 2 → α) : Matrix.vecCons x g 2 = g 1 := rfl
  have pr41 {α : Type} (x : α) (g : Fin 3 → α) : Matrix.vecCons x g 1 = g 0 := rfl
  have pr42 {α : Type} (x : α) (g : Fin 3 → α) : Matrix.vecCons x g 2 = g 1 := rfl
  have pr43 {α : Type} (x : α) (g : Fin 3 → α) : Matrix.vecCons x g 3 = g 2 := rfl
  have pr51 {α : Type} (x : α) (g : Fin 4 → α) : Matrix.vecCons x g 1 = g 0 := rfl
  have pr52 {α : Type} (x : α) (g : Fin 4 → α) : Matrix.vecCons x g 2 = g 1 := rfl
  have pr53 {α : Type} (x : α) (g : Fin 4 → α) : Matrix.vecCons x g 3 = g 2 := rfl
  have pr54 {α : Type} (x : α) (g : Fin 4 → α) : Matrix.vecCons x g 4 = g 3 := rfl
  refine ⟨A,B,X,L,?_,?_,?_,?_,?_,?_,strict,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k h; fin_cases i <;> fin_cases k <;> first | exact (h rfl).elim | norm_num [A]
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [B]
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [X]
  · intro i; fin_cases i <;> norm_num [A]
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [A]
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [B]
  · intro j; fin_cases j <;> norm_num [L,Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L,X,A,Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L,X,B,Fin.sum_univ_succ]
  · intro i k h; fin_cases i <;> fin_cases k <;> first | exact (h rfl).elim | norm_num [A,X,L,Fin.sum_univ_succ]
  · intro j l; fin_cases j <;> fin_cases l <;> norm_num [X,L,B,Fin.sum_univ_succ]
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [L]
  · intro i; fin_cases i <;> rfl
  · refine ⟨![1/4,1/6,1/6,1/6,0],rfl,by norm_num [Fin.sum_univ_succ],?_⟩
    intro i h; fin_cases i <;> first | exact (h rfl).elim | norm_num [A,pr21,pr31,pr32,pr41,pr42,pr43,pr51,pr52,pr53,pr54,Fin.sum_univ_succ]
  · intro T H K G v
    have hh : H = ![![20/27,-7/27,-2/9,-7/27], ![-7/27,20/27,-2/9,-7/27],
        ![-2/9,-2/9,2/3,-2/9], ![-7/27,-7/27,-2/9,20/27]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [pr21,pr31,pr32,pr41,pr42,pr43,pr51,pr52,pr53,pr54,H,T,X,A,L,Fin.sum_univ_succ]
    rw [hh]
    norm_num [pr21,pr31,pr32,pr41,pr42,pr43,pr51,pr52,pr53,pr54,G,K,v,A,X,B,L,Fin.sum_univ_succ]

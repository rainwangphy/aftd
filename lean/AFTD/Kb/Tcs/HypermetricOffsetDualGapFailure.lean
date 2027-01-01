import AFTD.Prelude

/-!
# hypermetric_offset_dual_gap_failure

Topic: combinatorics   Node: d56fed97a667

Provenance: original. Related work: OP-4383, arXiv:2612.38194 §4. Obstruction to the sufficient dual inequality for instability under offset perturbations at a stationary point. The source does not assert this inequality.

There exist real arrays A of size 6×6, Y of size 5×5 and X,L each of size 6×5, indexed from zero. A is symmetric with zero diagonal, strictly positive off-diagonal and vᵀAv<0 for every nonzero zero-sum real vector v of length 6. Y is symmetric and strictly positive entrywise. X is strictly positive entrywise and L is nonnegative entrywise. All columns of L sum to 1 and AL=X, XᵀL=Y. Write Bⱼₗ=Yⱼₗ/(1+δⱼₗ), where δ is 1 for equal indices and 0 otherwise. For all i,j we have ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ. For all i≠k we have Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1, and for all i we have ∑ⱼ Lᵢⱼ/Xᵢⱼ=1. For all i,j,l with j≠l and every real z satisfying z²=YⱼⱼYₗₗ, we have z/(XᵢⱼXᵢₗ)+z²/Yⱼₗ²≤2. Finally Y₀₀Y₁₁/Y₀₁²=1, while for j=0 and j=1 the expression (Yⱼⱼ/X₀ⱼ)²(∑ₗ(X₀ₗ/Bⱼₗ)²−∑ₖ(A₀ₖ/Xₖⱼ)²) equals 8/9.
-/

open Finset in
theorem hypermetric_offset_dual_gap_failure :
    ∃ (A : Fin 6 → Fin 6 → ℝ) (Y : Fin 5 → Fin 5 → ℝ)
      (X L : Fin 6 → Fin 5 → ℝ),
      (∀ i k, i ≠ k → 0 < A i k) ∧ (∀ j l, 0 < Y j l) ∧ (∀ i j, 0 < X i j) ∧
      (∀ i, A i i = 0) ∧ (∀ i k, A i k = A k i) ∧ (∀ j l, Y j l = Y l j) ∧
      (∀ v : Fin 6 → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
        (∑ i, ∑ k, v i * v k * A i k) < 0) ∧
      (∀ j, ∑ i, L i j = 1) ∧
      (∀ i j, ∑ k, A i k * L k j = X i j) ∧
      (∀ i j, ∑ l, L i l / (Y j l / (if j = l then 2 else 1)) = 1 / X i j) ∧
      (∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1) ∧
      (∀ j l, ∑ i, X i j * L i l = Y j l) ∧
      (∀ i j, 0 ≤ L i j) ∧
      (∀ i, ∑ j, L i j / X i j = 1) ∧
      (∀ i j l, j ≠ l → ∀ z : ℝ, z^2 = Y j j * Y l l →
        z/(X i j*X i l) + z^2/(Y j l)^2 ≤ 2) ∧
      (Y 0 0 * Y 1 1 / (Y 0 1)^2 = 1) ∧
      (∀ j : Fin 5, j = 0 ∨ j = 1 →
        (Y j j / X 0 j)^2 * ((∑ l, (X 0 l / (Y j l / (if j=l then 2 else 1)))^2)
          - (∑ k, (A 0 k / X k j)^2)) = 8/9) := by
  let r : Fin 6 → Fin 2 := ![0,0,0,1,1,1]
  let t : Fin 5 → Fin 3 := ![0,0,0,1,2]
  let W : Fin 2 → Fin 2 → ℝ := ![![1,4/3],![4/3,1]]
  let U : Fin 2 → Fin 3 → ℝ := ![![1/6,1/3,0],![1/6,0,1/3]]
  let V : Fin 2 → Fin 3 → ℝ := ![![1,2/3,4/3],![1,4/3,2/3]]
  let T : Fin 3 → Fin 3 → ℝ := ![![1,1,1],![1,2/3,4/3],![1,4/3,2/3]]
  let A := fun i k => if i=k then 0 else W (r i) (r k)
  let Y := fun j l => T (t j) (t l)
  let X := fun i j => V (r i) (t j)
  let L := fun i j => U (r i) (t j)
  have count (f : Fin 2 → ℝ) : ∑ i, f (r i) = 3*f 0 + 3*f 1 := by
    norm_num [r,Fin.sum_univ_succ]
    ring
  have tot (f : Fin 3 → ℝ) : ∑ j, f (t j) = 3*f 0+f 1+f 2 := by
    norm_num [t,Fin.sum_univ_succ]
    ring
  have yp (a b) : 0 < T a b := by fin_cases a <;> fin_cases b <;> norm_num [T]
  have ys (a b) : T a b = T b a := by fin_cases a <;> fin_cases b <;> norm_num [T]
  have act (f : Fin 2 → ℝ) (i) : (∑ k, A i k * f (r k)) =
      3*(W (r i) 0*f 0)+3*(W (r i) 1*f 1)-W (r i) (r i)*f (r i) := by
    have ee : (∑ k, if i=k then W (r i) (r k)*f (r k) else 0) = W (r i) (r i)*f (r i) := by simp
    rw [← count (fun g => W (r i) g * f g),← ee,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : i=k <;> simp [A,e]
  have neg (v : Fin 6 → ℝ) (nv : v ≠ 0) (hv : ∑ i, v i = 0) :
      (∑ i, ∑ k, v i * v k * A i k) < 0 := by
    let b : Fin 2 → ℝ := ![1,-1]
    have ww (i k) : W i k = 7/6 - b i*b k/6 := by
      fin_cases i <;> fin_cases k <;> norm_num [b,W]
    have q : (∑ i, ∑ k, v i * v k * A i k) =
        7/6*(∑ i, v i)^2 - (∑ i, v i*b (r i))^2/6 - (∑ i, v i^2) := by
      rw [show (∑ i, v i^2) = ∑ i, ∑ k, if i=k then v i^2 else 0 by simp]
      simp only [sq,sum_mul,mul_sum,sum_div,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      unfold A
      rw [ww]
      by_cases e : i=k
      · subst k
        simp
        generalize r i = a
        fin_cases a <;> norm_num [b] <;> ring
      · rw [if_neg e,if_neg e]; ring
    have hp : 0 < ∑ i, v i^2 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
      exact sum_pos' (fun k _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    rw [q,hv]
    linarith only [hp,sq_nonneg (∑ i, v i*b (r i))]
  refine ⟨A,Y,X,L,?_,?_,?_,?_,?_,?_,neg,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k e
    simp only [A,if_neg e]
    generalize r i = a
    generalize r k = b
    fin_cases a <;> fin_cases b <;> norm_num [W]
  · intro j l
    exact yp (t j) (t l)
  · intro i j
    unfold X
    generalize r i = a
    generalize t j = b
    fin_cases a <;> fin_cases b <;> norm_num [V]
  · intro i
    simp [A]
  · intro i k
    have ws (a b) : W a b = W b a := by fin_cases a <;> fin_cases b <;> norm_num [W]
    unfold A
    by_cases e : i=k
    · subst i; rfl
    · rw [if_neg e,if_neg (Ne.symm e),ws]
  · intro j l
    exact ys (t j) (t l)
  · intro j
    unfold L
    rw [count (fun g => U g (t j))]
    generalize t j = a
    fin_cases a <;> norm_num [U,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i j
    unfold L X
    rw [act (fun g => U g (t j))]
    generalize r i = a
    generalize t j = b
    fin_cases a <;> fin_cases b <;> norm_num [U,W,V,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i j
    let f := fun b => U (r i) b / T (t j) b
    calc
      _ = ∑ l, (f (t l) + if j=l then f (t l) else 0) := by
        refine sum_congr rfl fun l _ => ?_
        by_cases e : j=l
        · simp only [L,Y,f,if_pos e]; ring
        · simp [L,Y,f,e]
      _ = _ := by
        rw [sum_add_distrib,tot f]
        simp only [sum_ite_eq,mem_univ,if_true]
        unfold f X
        generalize r i = a
        generalize t j = b
        fin_cases a <;> fin_cases b <;> norm_num [U,V,T,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i k e
    unfold L X
    rw [tot (fun b => U (r k) b/V (r i) b)]
    simp only [A,if_neg e]
    generalize r i = a
    generalize r k = b
    fin_cases a <;> fin_cases b <;> norm_num [U,V,W,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro j l
    unfold X L Y
    rw [count (fun g => V g (t j)*U g (t l))]
    generalize t j = a
    generalize t l = b
    fin_cases a <;> fin_cases b <;> norm_num [V,U,T]
  · intro i j
    unfold L
    generalize r i = a
    generalize t j = b
    fin_cases a <;> fin_cases b <;> norm_num [U,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i
    unfold L X
    rw [tot (fun b => U (r i) b/V (r i) b)]
    generalize r i = a
    fin_cases a <;> norm_num [U,V,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i j l e z hz
    have tags : t j = t l → t j = 0 := by
      fin_cases j <;> fin_cases l <;> try contradiction
      all_goals decide
    unfold X Y
    unfold Y at hz
    generalize r i = a
    generalize t j = b at tags hz ⊢
    generalize t l = c at tags hz ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at tags
    all_goals norm_num [T,V] at hz ⊢
    all_goals first | nlinarith only [hz] | rcases hz with rfl|rfl <;> norm_num
  · norm_num [Y,t,T]
  · intro j hj
    rcases hj with rfl|rfl <;> norm_num [Fin.sum_univ_succ,Y,X,A,W,V,T,t,r,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    all_goals
      simp +decide
      norm_num

import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricThreeBlockCnd

/-!
# hypermetric_inverse_offdiag_failure

Topic: combinatorics   Node: 212392be341a

Provenance: original. Related work: OP-4383, arXiv:2612.38194 §4. Counterexample to the inverse sign shortcut for hypermetric_stationary_coordinates. The paper does not assert this sign.

There exist real arrays A of size 10×10, B of size 9×9, X and L each of size 10×9, indexed starting at 0, and a real vector h of length 10 with the following properties. A is symmetric with zero diagonal and strictly positive off-diagonals. B is symmetric with all entries strictly positive. X has strictly positive entries. For every nonzero real vector v of length 10 with sum zero, vᵀAv<0. All columns of L sum to one. For every i,j we have ∑ₖ Aᵢₖ Lₖⱼ=Xᵢⱼ and ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ. For every i≠k we have Aᵢₖ ∑ⱼ Lₖⱼ/Xᵢⱼ=1. For every j,l the value (∑ᵢ Xᵢⱼ Lᵢₗ)/Bⱼₗ equals 2 when j=l and 1 otherwise. Every entry of L is nonnegative. Ah equals the coordinate unit vector of index 7 and h₈<0.
-/

open Finset in
theorem hypermetric_inverse_offdiag_failure :
    ∃ (A : Fin 10 → Fin 10 → ℝ) (B : Fin 9 → Fin 9 → ℝ)
      (X L : Fin 10 → Fin 9 → ℝ) (h : Fin 10 → ℝ),
      (∀ i k, i ≠ k → 0 < A i k) ∧ (∀ j l, 0 < B j l) ∧ (∀ i j, 0 < X i j) ∧
      (∀ i, A i i = 0) ∧ (∀ i k, A i k = A k i) ∧ (∀ j l, B j l = B l j) ∧
      (∀ v : Fin 10 → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
        (∑ i, ∑ k, v i * v k * A i k) < 0) ∧
      (∀ j, ∑ i, L i j = 1) ∧
      (∀ i j, ∑ k, A i k * L k j = X i j) ∧
      (∀ i j, ∑ l, L i l / B j l = 1 / X i j) ∧
      (∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1) ∧
      (∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1) ∧
      (∀ i j, 0 ≤ L i j) ∧
      (∀ i, ∑ k, A i k * h k = if i = 7 then 1 else 0) ∧ h 8 < 0 := by
  let r : Fin 10 → Fin 3 := ![0,0,0,1,1,1,1,2,2,2]
  let t : Fin 9 → Fin 2 := ![0,0,0,0,1,1,1,1,1]
  let W : Fin 3 → Fin 3 → ℝ := ![![5/4,5/4,5/4],![5/4,5/16,5/8],![5/4,5/8,15/16]]
  let U : Fin 3 → Fin 2 → ℝ := ![![1/5,0],![0,1/5],![2/15,1/15]]
  let V : Fin 3 → Fin 2 → ℝ := ![![1,5/4],![1,5/16],![1,5/8]]
  let Y : Fin 2 → Fin 2 → ℝ := ![![1,1],![1,3/8]]
  let u : Fin 3 → ℝ := ![2/15,16/75,-4/225]
  let A := fun i k => if i=k then 0 else W (r i) (r k)
  let B := fun j l => Y (t j) (t l) / (if j=l then 2 else 1)
  let X := fun i j => V (r i) (t j)
  let L := fun i j => U (r i) (t j)
  let h := fun k => u (r k) - if k = (7 : Fin 10) then 16/15 else 0
  have count (f : Fin 3 → ℝ) : ∑ i, f (r i) = 3*f 0 + 4*f 1 + 3*f 2 := by
    norm_num [r,Fin.sum_univ_succ]
    ring
  have tot (f : Fin 2 → ℝ) : ∑ j, f (t j) = 4*f 0+5*f 1 := by
    norm_num [t,Fin.sum_univ_succ]
    ring
  have act (f : Fin 3 → ℝ) (i) : (∑ k, A i k * f (r k)) =
      3*(W (r i) 0*f 0)+4*(W (r i) 1*f 1)+3*(W (r i) 2*f 2)-W (r i) (r i)*f (r i) := by
    have ee : (∑ k, if i=k then W (r i) (r k)*f (r k) else 0) = W (r i) (r i)*f (r i) := by simp
    rw [← count (fun g => W (r i) g * f g),← ee,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : i=k <;> simp [A,e]
  refine ⟨A,B,X,L,h,?_,?_,?_,?_,?_,?_,hypermetric_three_block_cnd r count,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k e
    simp only [A,if_neg e]
    generalize r i = a
    generalize r k = b
    fin_cases a <;> fin_cases b <;> norm_num [W]
  · intro j l
    unfold B
    have yp (a b) : 0 < Y a b := by fin_cases a <;> fin_cases b <;> norm_num [Y]
    exact div_pos (yp _ _) (by split <;> norm_num)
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
    have ys (a b) : Y a b = Y b a := by fin_cases a <;> fin_cases b <;> norm_num [Y]
    unfold B
    by_cases e : j=l
    · subst j; rfl
    · rw [if_neg e,if_neg (Ne.symm e),ys]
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
    let f := fun b => U (r i) b / Y (t j) b
    calc
      _ = ∑ l, (f (t l) + if j=l then f (t l) else 0) := by
        refine sum_congr rfl fun l _ => ?_
        by_cases e : j=l
        · simp only [L,B,f,if_pos e]; ring
        · simp [L,B,f,e]
      _ = _ := by
        rw [sum_add_distrib,tot f]
        simp only [sum_ite_eq,mem_univ,if_true]
        unfold f X
        generalize r i = a
        generalize t j = b
        fin_cases a <;> fin_cases b <;> norm_num [U,V,Y]
  · intro i k e
    unfold L X
    rw [tot (fun b => U (r k) b/V (r i) b)]
    simp only [A,if_neg e]
    generalize r i = a
    generalize r k = b
    fin_cases a <;> fin_cases b <;> norm_num [U,V,W]
  · intro j l
    unfold X L B
    rw [count (fun g => V g (t j)*U g (t l))]
    generalize t j = a
    generalize t l = b
    split <;> fin_cases a <;> fin_cases b <;> norm_num [V,U,Y,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i j
    unfold L
    generalize r i = a
    generalize t j = b
    fin_cases a <;> fin_cases b <;> norm_num [U,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i
    unfold h
    simp only [mul_sub,sum_sub_distrib,act u,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    unfold A
    rw [show r 7 = 2 from rfl]
    split
    · subst i; rw [show r 7 = 2 from rfl]; norm_num [u,W,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · generalize r i = a
      fin_cases a <;> norm_num [W,u,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · change -4/225 - (0:ℝ) < 0
    norm_num

import AFTD.Prelude

/-!
# hypermetric_tetrahedron_coupling_failure

Topic: combinatorics   Node: 0d7a538e83c4

Provenance: original. Related work: OP-4383, obstruction to a proposed weighted arithmetic mean proof in the coordinates of arXiv:2612.38194, Proposition 4.3. Take four positive sites at a regular tetrahedron of squared side one and transverse negative centers v.

Put x=(1,7/17,12/5,12/5) and v=(−1/2,1/6,1/6,1/6), indexed by Fin 4. Let qⱼ=xⱼ−3/8−vⱼ², let Bⱼⱼ=qⱼ and Bⱼₗ=(vⱼ−vₗ)²+qⱼ+qₗ off the diagonal, and let Xᵢⱼ=xⱼ for i=0,1,2,3 and X₄ⱼ=1. All qⱼ are positive. Every nonnegative real G indexed by i,k in Fin 5 and j,l in Fin 4 with Gᵢᵢⱼₗ=0, ∑ᵢₖGᵢₖⱼₗ=1+δⱼₗ, ∑ₖₗGᵢₖⱼₗ=1 for each i,j and ∑ᵢⱼGᵢₖⱼₗ=1 for each k,l satisfies 20 < ∑ᵢₖⱼₗ Gᵢₖⱼₗ Bⱼₗ/(XᵢⱼXₖₗ).
-/

open Finset in
theorem hypermetric_tetrahedron_coupling_failure :
    let x : Fin 4 → ℝ := ![1,7/17,12/5,12/5]
    let v : Fin 4 → ℝ := ![-1/2,1/6,1/6,1/6]
    let q := fun j => x j - 3/8 - (v j)^2
    let B := fun j l => if j = l then q j else (v j - v l)^2 + q j + q l
    let X := fun (i : Fin 5) (j : Fin 4) => if i = 4 then 1 else x j
    (∀ j, 0 < q j) ∧ ∀ G : Fin 5 → Fin 5 → Fin 4 → Fin 4 → ℝ,
      (∀ i k j l, 0 ≤ G i k j l) →
      (∀ i j l, G i i j l = 0) →
      (∀ j l, (∑ i, ∑ k, G i k j l) = if j = l then 2 else 1) →
      (∀ i j, (∑ k, ∑ l, G i k j l) = 1) →
      (∀ k l, (∑ i, ∑ j, G i k j l) = 1) →
      20 < ∑ i, ∑ k, ∑ j, ∑ l, G i k j l * (B j l / (X i j * X k l)) := by
  intro x v q B X
  constructor
  · intro j
    fin_cases j <;> norm_num [q,x,v]
  intro G g g0 gb gc gd
  let H := fun j l => B j l / (x j * x l)
  let gap : Fin 4 → ℝ := ![0, -239/200,97/200,97/200]
  have sym (j l : Fin 4) : H j l = H l j := by
    by_cases h : j = l
    · rw [h]
    simp only [H,B,if_neg h,if_neg (Ne.symm h)]
    ring
  have adjust (j l : Fin 4) : gap j ≤ (x j - 1) * H j l := by
    fin_cases j <;> fin_cases l <;> norm_num [H,B,q,x,v,gap]
  have lhs (i k : Fin 5) (j l : Fin 4) :
      G i k j l * H j l + (if i = 4 then G i k j l * gap j else 0) +
      (if k = 4 then G i k j l * gap l else 0) ≤
      G i k j l * (B j l / (X i j * X k l)) := by
    have xp (a : Fin 4) : 0 < x a := by fin_cases a <;> norm_num [x]
    have xj := (xp j).ne'
    have xl := (xp l).ne'
    by_cases m : i = 4
    · subst i
      by_cases n : k = 4
      · subst k
        simp [g0]
      simp only [X, if_true, if_neg n, add_zero, one_mul]
      have id : B j l / x l = x j * H j l := by
        unfold H
        field_simp
      rw [id]
      linarith only [mul_le_mul_of_nonneg_left (adjust j l) (g 4 k j l)]
    by_cases n : k = 4
    · subst k
      simp only [X,if_true,if_neg m, add_zero, mul_one]
      have id : B j l / x j = x l * H j l := by
        unfold H
        field_simp
      have b := adjust l j
      rw [sym l j] at b
      rw [id]
      linarith only [mul_le_mul_of_nonneg_left b (g i 4 j l)]
    simp [m,n,H,X]
  have sumLH := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ =>
    sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun l _ => lhs i k j l
  have s1 : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * H j l) =
      ∑ j, ∑ l, (if j = l then 2 else 1) * H j l := by
    have f : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * H j l) =
        ∑ j, ∑ l, ∑ i, ∑ k, G i k j l * H j l := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (f := fun a : Fin 5 × Fin 5 => fun b : Fin 4 × Fin 4 =>
          G a.1 a.2 b.1 b.2 * H b.1 b.2) (s := univ) (t := univ))
    rw [f]
    simp only [← sum_mul, gb]
  have s2 : (∑ i, ∑ k, ∑ j, ∑ l, if i = 4 then G i k j l * gap j else 0) =
      ∑ j, gap j := by
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
    rw [sum_comm]
    simp only [← sum_mul,gc,one_mul]
  have s3 : (∑ i, ∑ k, ∑ j, ∑ l, if k = 4 then G i k j l * gap l else 0) =
      ∑ l, gap l := by
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq',mem_univ, if_true]
    have f : (∑ i, ∑ j, ∑ l, G i 4 j l * gap l) = ∑ l, ∑ i, ∑ j, G i 4 j l * gap l := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (f := fun a : Fin 5 × Fin 4 => fun l : Fin 4 => G a.1 4 a.2 l * gap l)
          (s := univ) (t := univ))
    rw [f]
    simp only [← sum_mul,gd,one_mul]
  simp only [sum_add_distrib] at sumLH
  rw [s1,s2,s3] at sumLH
  apply lt_of_lt_of_le _ sumLH
  simp only [Fin.sum_univ_succ,H,B,q,v,x,gap,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.succ_inj,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),↓reduceIte]
  norm_num

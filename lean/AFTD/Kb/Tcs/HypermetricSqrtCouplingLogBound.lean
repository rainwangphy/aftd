import AFTD.Prelude

/-!
# hypermetric_sqrt_coupling_log_bound

Topic: combinatorics   Node: 680bcba49d51

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let A,B,X be real arrays indexed by I×I, J×J, I×J with I,J finite, A positive off the diagonal and B,X positive. Suppose nonnegative weights Gᵢₖⱼₗ have the four marginals 1−δᵢₖ, 1+δⱼₗ, 1,1 on (i,k), (j,l), (i,j), (k,l), respectively. If the weighted sum of the square roots of AᵢₖBⱼₗ/(XᵢⱼXₖₗ) is at most the number of ordered distinct pairs of I, then the sum of log Aᵢₖ over i≠k plus the sum of (1+δⱼₗ) log Bⱼₗ is at most twice the sum of log Xᵢⱼ.
-/

open Finset in
theorem hypermetric_sqrt_coupling_log_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X : I → J → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (G : I → I → J → J → ℝ) (g : ∀ i k j l, 0 ≤ G i k j l)
    (ga : ∀ i k, (∑ j, ∑ l, G i k j l) = if i = k then 0 else 1)
    (gb : ∀ j l, (∑ i, ∑ k, G i k j l) = if j = l then 2 else 1)
    (gc : ∀ i j, (∑ k, ∑ l, G i k j l) = 1)
    (gd : ∀ k l, (∑ i, ∑ j, G i k j l) = 1)
    (hm : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l *
      Real.sqrt (A i k * B j l / (X i j * X k l))) ≤ ∑ i : I, ∑ k : I, if i = k then (0:ℝ) else 1) :
    (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
      (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) ≤
      2 * ∑ i, ∑ j, Real.log (X i j) := by
  have term (i k : I) (j l : J) :
      G i k j l * Real.log (A i k) + G i k j l * Real.log (B j l) -
      G i k j l * Real.log (X i j) - G i k j l * Real.log (X k l) ≤
      2 * (G i k j l * Real.sqrt (A i k * B j l / (X i j * X k l))) - 2 * G i k j l := by
    by_cases e : i = k
    · subst k
      have gg : G i i j l = 0 := by
        have zero := ga i i
        rw [if_pos rfl] at zero
        have r := (sum_eq_zero_iff_of_nonneg
          (fun a _ => sum_nonneg fun b _ => g i i a b)).mp zero j (mem_univ _)
        exact (sum_eq_zero_iff_of_nonneg (fun b _ => g i i j b)).mp r l (mem_univ _)
      simp [gg]
    have a := ha i k e
    have b := hb j l
    have c := hx i j
    have d := hx k l
    have r := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (Real.sqrt_pos.mpr (div_pos (mul_pos a b) (mul_pos c d)))) (g i k j l)
    rw [Real.log_sqrt (div_nonneg (mul_pos a b).le (mul_pos c d).le),Real.log_div (mul_pos a b).ne' (mul_pos c d).ne', Real.log_mul a.ne' b.ne',
      Real.log_mul c.ne' d.ne'] at r
    linarith only [r]
  have full := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun l _ => term i k j l
  simp only [sum_add_distrib,sum_sub_distrib] at full
  have t1 : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * Real.log (A i k)) =
      ∑ i, ∑ k, if i = k then 0 else Real.log (A i k) := by
    simp only [← sum_mul, ga, ite_mul,zero_mul,one_mul]
  have flip (f : I → I → J → J → ℝ) :
      (∑ i, ∑ k, ∑ j, ∑ l, f i k j l) = ∑ j, ∑ l, ∑ i, ∑ k, f i k j l := by
    simpa only [Fintype.sum_prod_type] using
      (sum_comm (f := fun x : I × I => fun y : J × J => f x.1 x.2 y.1 y.2)
        (s := univ) (t := univ))
  have swap (f : I → I → J → J → ℝ) :
      (∑ i, ∑ k, ∑ j, ∑ l, f i k j l) = ∑ i, ∑ j, ∑ k, ∑ l, f i k j l := by
    exact sum_congr rfl fun i _ => sum_comm
  have t2 : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * Real.log (B j l)) =
      ∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l) := by
    rw [flip]
    simp only [← sum_mul, gb]
  have t3 : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * Real.log (X i j)) =
      ∑ i, ∑ j, Real.log (X i j) := by
    rw [swap]
    simp only [← sum_mul,gc,one_mul]
  have t4 : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l * Real.log (X k l)) =
      ∑ k, ∑ l, Real.log (X k l) := by
    rw [swap]
    have f : (∑ i, ∑ j, ∑ k, ∑ l, G i k j l * Real.log (X k l)) =
        ∑ k, ∑ l, ∑ i, ∑ j, G i k j l * Real.log (X k l) := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (f := fun x : I × J => fun y : I × J => G x.1 y.1 x.2 y.2 * Real.log (X y.1 y.2))
          (s := univ) (t := univ))
    rw [f]
    simp only [← sum_mul,gd,one_mul]
  rw [t1,t2,t3,t4] at full
  simp only [← mul_sum, ga] at full
  linarith only [full,hm]

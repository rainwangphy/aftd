import AFTD.Prelude

/-!
# hypermetric_cost_lower_bound

Topic: combinatorics   Node: 82383e3599bd

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Summing a pointwise lower bound 1+p(log Aᵢₖ+log Bⱼₗ−log Xᵢⱼ−log Xₖₗ)+c on a cost R against nonnegative G with marginals 1−δᵢₖ,1+δⱼₗ,1,1 yields the total-mass term plus p times the corresponding signed marginal log sums.
-/

open Finset in
theorem hypermetric_cost_lower_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X : I → J → ℝ)
    (G : I → I → J → J → ℝ) (g : ∀ i k j l, 0 ≤ G i k j l)
    (ga : ∀ i k, (∑ j, ∑ l, G i k j l) = if i = k then 0 else 1)
    (gb : ∀ j l, (∑ i, ∑ k, G i k j l) = if j = l then 2 else 1)
    (gc : ∀ i j, (∑ k, ∑ l, G i k j l) = 1)
    (gd : ∀ k l, (∑ i, ∑ j, G i k j l) = 1)
    (p c : ℝ) (R : I → I → J → J → ℝ)
    (step : ∀ i k j l, 1 + p * (Real.log (A i k) + Real.log (B j l) -
      Real.log (X i j) - Real.log (X k l)) + c ≤ R i k j l) :
    (1+c) * ((Fintype.card I:ℝ)*Fintype.card J) +
      p * ((∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
        (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) -
        2 * ∑ i, ∑ j, Real.log (X i j)) ≤
    ∑ i, ∑ k, ∑ j, ∑ l, G i k j l * R i k j l := by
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

  have tot : (∑ i, ∑ k, ∑ j, ∑ l, G i k j l) = (Fintype.card I:ℝ)*Fintype.card J := by
    rw [swap]
    simp [gc]
  have hh (i k : I) (j l : J) :
      (1+c)*G i k j l + p * (G i k j l * Real.log (A i k) + G i k j l * Real.log (B j l) -
      G i k j l * Real.log (X i j) - G i k j l * Real.log (X k l)) ≤
        G i k j l * R i k j l := by
    linarith only [mul_le_mul_of_nonneg_left (step i k j l) (g i k j l)]
  have full := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun l _ => hh i k j l
  simp only [sum_add_distrib,← mul_sum (a := p),← mul_sum (a := 1+c)] at full
  simp only [sum_add_distrib,sum_sub_distrib] at full
  rw [tot,t1,t2,t3,t4] at full
  linarith only [full]

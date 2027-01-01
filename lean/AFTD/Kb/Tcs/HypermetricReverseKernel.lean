import AFTD.Prelude

/-!
# hypermetric_reverse_kernel

Topic: combinatorics   Node: 6cb1aaeeebc8

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

Suppose a real square array T has a strictly positive left null vector w and right null vector p. If Tⱼₗ is nonpositive whenever pⱼ and pₗ are on opposite sides of the cut p>0, then the positive part of p is also in the kernel.
-/

open Finset in
theorem hypermetric_reverse_kernel {J : Type*} [Fintype J]
    (T : J → J → ℝ) (w p : J → ℝ) (hw : ∀ j, 0 < w j)
    (col : ∀ l, ∑ j, w j * T j l = 0) (row : ∀ j, ∑ l, T j l * p l = 0)
    (cross : ∀ j l, ¬ (0 < p j ↔ 0 < p l) → T j l ≤ 0) :
    ∀ j, ∑ l, T j l * max (p l) 0 = 0 := by
  let f (j) := ∑ l, T j l * max (p l) 0
  have le (j) : f j ≤ 0 := by
    by_cases h : 0 < p j
    · rw [← row j]
      refine sum_le_sum fun l _ => ?_
      by_cases g : 0 < p l
      · rw [max_eq_left g.le]
      exact mul_le_mul_of_nonpos_left (le_max_left _ _) (cross j l (fun e => g (e.mp h)))
    · refine sum_nonpos fun l _ => ?_
      by_cases g : 0 < p l
      · exact mul_nonpos_of_nonpos_of_nonneg (cross j l (fun e => h (e.mpr g))) (le_max_right _ _)
      rw [max_eq_right (le_of_not_gt g),mul_zero]
  have total : (∑ j, w j * f j) = 0 := by
    unfold f
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,col,zero_mul,sum_const_zero]
  intro j
  by_contra no
  have neg : (∑ k, w k * f k) < ∑ _k : J, (0:ℝ) :=
    sum_lt_sum (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k).le (le k))
      ⟨j,mem_univ _,mul_neg_of_pos_of_neg (hw j) (lt_of_le_of_ne (le j) no)⟩
  rw [sum_const_zero,total] at neg
  exact (lt_irrefl _) neg

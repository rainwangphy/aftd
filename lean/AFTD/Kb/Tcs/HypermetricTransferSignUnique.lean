import AFTD.Prelude

/-!
# hypermetric_transfer_sign_unique

Topic: combinatorics   Node: 81b41ea2a1a5

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let R be a finite real matrix with column sums one and nonnegative off-diagonal entries. Suppose the only zero-sum fixed vector is zero. Every fixed vector of total mass one is nonnegative.
-/

open Finset in
theorem hypermetric_transfer_sign_unique {I : Type*} [Fintype I]
    (R : I → I → ℝ) (p : I → ℝ) (col : ∀ k, ∑ i, R i k = 1)
    (mass : ∑ i, p i = 1)
    (fix : ∀ i, ∑ k, R i k * p k = p i) (pos : ∀ i k, i ≠ k → 0 ≤ R i k)
    (uniq : ∀ x : I → ℝ, (∑ i, x i) = 0 → (∀ i, ∑ k, R i k * x k = x i) → x = 0) :
    ∀ i, 0 ≤ p i := by
  let q := fun k => max (p k) 0
  have le (i) : q i ≤ ∑ k, R i k * q k := by
    by_cases h : 0 ≤ p i
    · change max (p i) 0 ≤ _
      rw [max_eq_left h]
      conv_lhs => rw [← fix i]
      refine sum_le_sum fun k _ => ?_
      by_cases hi : i = k
      · subst k
        exact le_of_eq (by unfold q; rw [max_eq_left h])
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pos i k hi)
    · change max (p i) 0 ≤ _
      rw [max_eq_right (not_le.mp h).le]
      refine sum_nonneg fun k _ => ?_
      by_cases hi : i = k
      · subst k
        unfold q
        rw [max_eq_right (not_le.mp h).le,mul_zero]
      exact mul_nonneg (pos i k hi) (le_max_right _ _)
  have tot : ∑ i, ∑ k, R i k * q k = ∑ i, q i := by
    rw [sum_comm]
    simp only [← sum_mul,col,one_mul]
  have eq (i) : q i = ∑ k, R i k * q k := by
    by_contra h
    exact (sum_lt_sum (fun k _ => le k) ⟨i,mem_univ i,lt_of_le_of_ne (le i) h⟩).ne tot.symm
  let a := ∑ i, q i
  have ha : 0 < a := lt_of_lt_of_le (show 0 < ∑ i, p i by rw [mass]; norm_num)
    (sum_le_sum fun k _ => le_max_left _ _)
  have zz := uniq (fun k => q k - p k * a) (by rw [sum_sub_distrib,← sum_mul,mass,one_mul]; exact sub_self a)
    (fun i => by simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,fix]; rw [← eq i])
  intro i
  have t : q i - p i * a = 0 := congrFun zz i
  exact nonneg_of_mul_nonneg_left (by rw [← sub_eq_zero.mp t]; exact le_max_right _ _) ha

import AFTD.Prelude

/-!
# hypermetric_stochastic_sign

Topic: combinatorics   Node: 2e99f03fc564

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let R be a real nonnegative square matrix on a finite type with column sums one. If each pair of columns has a row where both entries are positive, then any invariant vector with total mass one is nonnegative.
-/

open Finset in
theorem hypermetric_stochastic_sign {I : Type*} [Fintype I]
    (R : I → I → ℝ) (p : I → ℝ)
    (col : ∀ k, ∑ i, R i k = 1)
    (mass : ∑ i, p i = 1)
    (fix : ∀ i, ∑ k, R i k * p k = p i)
    (pos : ∀ i k, 0 ≤ R i k)
    (overlap : ∀ k l, ∃ i, 0 < R i k ∧ 0 < R i l) :
    ∀ k, 0 ≤ p k := by
  classical
  let q := fun k => max (p k) 0
  have le (i) : q i ≤ ∑ k, R i k * q k := by
    apply max_le
    · conv_lhs => rw [← fix i]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (pos i k)
    · exact sum_nonneg fun k _ => mul_nonneg (pos i k) (le_max_right _ _)
  have tot : ∑ i, ∑ k, R i k * q k = ∑ i, q i := by
    rw [sum_comm]
    simp only [← sum_mul,col,one_mul]
  have eq (i) : q i = ∑ k, R i k * q k := by
    by_contra h
    exact (sum_lt_sum (fun k _ => le k) ⟨i,mem_univ i,lt_of_le_of_ne (le i) h⟩).ne tot.symm
  have good : ∃ l, 0 < p l := by
    by_contra! h
    have := sum_nonpos (s:=univ) fun l _ => h l
    linarith
  intro k
  by_contra! hk
  obtain ⟨l,hl⟩ := good
  obtain ⟨i,hi,hj⟩ := overlap k l
  have hq : 0 < q i := by
    rw [eq]
    exact sum_pos' (fun t _ => mul_nonneg (pos i t) (le_max_right _ _))
      ⟨l,mem_univ l,mul_pos hj (lt_of_lt_of_le hl (le_max_left _ _))⟩
  have hlt : p i < q i := by
    rw [← fix i, eq]
    refine sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (pos i t))
      ⟨k,mem_univ k,mul_lt_mul_of_pos_left (lt_of_lt_of_le hk (le_max_right _ _)) hi⟩
  exact (lt_irrefl (q i)) (max_lt hlt hq)

import AFTD.Prelude

/-!
# ejr_grid_fee_bound

Topic: social_choice   Node: bbe99ae50818

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

For a rectangular array, suppose row and column weights each sum to at least L and each positive pair has combined price at least q. Then the total weighted price is at least Lq.
-/

open Finset

theorem ejr_grid_fee_bound {α β : Type} {X : Finset α} {Y : Finset β}
    {d p : α → ℕ} {e r : β → ℕ} {q L : ℕ}
    (dx : L ≤ ∑ i ∈ X, d i) (ey : L ≤ ∑ j ∈ Y, e j)
    (fee : ∀ i ∈ X, ∀ j ∈ Y, 0 < d i → 0 < e j → q ≤ p i + r j) :
    L*q ≤ (∑ i ∈ X, d i*p i) + ∑ j ∈ Y, e j*r j := by
  classical
  by_cases zero : L = 0
  · simp [zero]
  have pos : ∃ i ∈ X, 0 < d i := by
    by_contra! h
    have u : ∑ i ∈ X, d i = 0 := sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (h i hi))
    omega
  obtain ⟨i,hi,di⟩ := pos
  let S := X.filter fun i => 0 < d i
  obtain ⟨b,hb,low⟩ := S.exists_min_image p ⟨i,mem_filter.mpr ⟨hi,di⟩⟩
  have row : L*p b ≤ ∑ i ∈ X, d i*p i := by
    refine (Nat.mul_le_mul_right _ dx).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i h
    by_cases pos : 0 < d i
    · exact Nat.mul_le_mul_left _ (low i (mem_filter.mpr ⟨h,pos⟩))
    simp [Nat.eq_zero_of_not_pos pos]
  have col : L*(q-p b) ≤ ∑ j ∈ Y, e j*r j := by
    refine (Nat.mul_le_mul_right _ ey).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro j h
    by_cases pos : 0 < e j
    · obtain ⟨u,v⟩ := mem_filter.mp hb
      have := fee b u j h v pos
      exact Nat.mul_le_mul_left _ (by omega)
    simp [Nat.eq_zero_of_not_pos pos]
  refine le_trans ?_ (Nat.add_le_add row col)
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

import AFTD.Prelude

/-!
# dyadic_hitting_recurrence_sum

Topic: online_algorithms   Node: a6382f94695b

Provenance: helper lemma. arXiv:2611.31034, Section 5.3

For sequences H and A of length h + 1 with H 0 = A 0, H i ≥ 1, and H i = (1/2) * H (i - 1) + A i for 1 ≤ i ≤ h, the sum of A i over i from 0 to h is at least 1 + h / 2.
-/

lemma dyadic_hitting_recurrence_sum_eq (h : ℕ)
    (H A : ℕ → ℝ)
    (h_base : H 0 = A 0)
    (h_rec : ∀ i, 1 ≤ i → i ≤ h → H i = (1 / 2 : ℝ) * H (i - 1) + A i) :
    ∑ i ∈ Finset.range (h + 1), A i = H h + (1 / 2 : ℝ) * ∑ i ∈ Finset.range h, H i := by
  induction' h with h ih
  · simp [h_base]
  · rw [Finset.sum_range_succ, ih (fun i hi1 hih => h_rec i hi1 (Nat.le_succ_of_le hih))]
    have h_rec_succ : H (h + 1) = (1 / 2 : ℝ) * H h + A (h + 1) :=
      h_rec (h + 1) (Nat.succ_le_succ (Nat.zero_le h)) (le_refl (h + 1))
    rw [Finset.sum_range_succ]
    linarith

/-- Summing the one-group dyadic online hitting recurrence yields cost at least 1 + h/2. -/
theorem dyadic_hitting_recurrence_sum (h : ℕ)
    (H A : ℕ → ℝ)
    (h_base : H 0 = A 0)
    (h_ge_one : ∀ i ≤ h, 1 ≤ H i)
    (h_rec : ∀ i, 1 ≤ i → i ≤ h → H i = (1 / 2 : ℝ) * H (i - 1) + A i) :
    1 + (h : ℝ) / 2 ≤ ∑ i ∈ Finset.range (h + 1), A i := by
  rw [dyadic_hitting_recurrence_sum_eq h H A h_base h_rec]
  have h_Hh : 1 ≤ H h := h_ge_one h (le_refl h)
  have h_sum : (h : ℝ) ≤ ∑ i ∈ Finset.range h, H i := by
    have : ∑ i ∈ Finset.range h, (1 : ℝ) ≤ ∑ i ∈ Finset.range h, H i := by
      apply Finset.sum_le_sum
      intro i hi
      exact h_ge_one i (Nat.le_of_lt (Finset.mem_range.mp hi))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact this
  linarith

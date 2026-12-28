import AFTD.Prelude

/-!
# binomial_expansion_pow_sub_one_of_le

Topic: quantum   Node: 5ca429f4193b

Provenance: helper lemma. arXiv:2612.34759

For any natural numbers m ≤ n and any real number c, the binomial expansion yields (1+c)^m - 1 = ∑_{k=1}^n binom(m, k) c^k.
-/

open scoped BigOperators in
/-- Binomial expansion of (1 + c)^m - 1 up to upper index n ≥ m. -/
theorem binomial_expansion_pow_sub_one_of_le (m n : ℕ) (hmn : m ≤ n) (c : ℝ) :
    (1 + c) ^ m - 1 = ∑ k ∈ Finset.Ico 1 (n + 1), (m.choose k : ℝ) * c ^ k := by
  have hpow : (1 + c) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * c ^ k := by
    rw [add_comm 1 c, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp [mul_comm]
  have hsplit1 : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * c ^ k =
      1 + ∑ k ∈ Finset.Ico 1 (m + 1), (m.choose k : ℝ) * c ^ k := by
    have h1 : 1 ≤ m + 1 := by omega
    have h2 := (Finset.sum_range_add_sum_Ico (fun k => (m.choose k : ℝ) * c ^ k) h1).symm
    rw [Finset.sum_range_one] at h2
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h2
    exact h2
  have hsplit2 : ∑ k ∈ Finset.Ico 1 (n + 1), (m.choose k : ℝ) * c ^ k =
      ∑ k ∈ Finset.Ico 1 (m + 1), (m.choose k : ℝ) * c ^ k := by
    have hsplit := (Finset.sum_Ico_consecutive (fun k => (m.choose k : ℝ) * c ^ k)
      (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n + 1)).symm
    rw [hsplit]
    have hzero : ∑ k ∈ Finset.Ico (m + 1) (n + 1), (m.choose k : ℝ) * c ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      have : m < k := by omega
      rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul]
    rw [hzero, add_zero]
  rw [hpow, hsplit1, add_sub_cancel_left, hsplit2]

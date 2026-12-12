import AFTD.Prelude

/-!
# integer_prod_le_pow_three_of_sum

Topic: data_structures   Node: e3438d011f33

Provenance: helper lemma. arXiv:2612.15821 Proposition 25 proof

For any finite family of natural numbers x indexed by a finite type ι such that 1 ≤ x i for all i, the product ∏ i, (x i : ℝ) is at most 3 ^ ((∑ i, (x i : ℝ)) / 3).
-/

private lemma integer_prod_le_pow_three_of_sum_nat_cube_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> norm_num
    · have hge : 3 ≤ n := Nat.le_of_not_lt hn
      have hstep_real : ((n : ℝ) + 1) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by
        have h1 : (n : ℝ) + 1 ≤ (4 / 3) * n := by
          have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hge
          linarith
        have h2 : ((n : ℝ) + 1) ^ 3 ≤ ((4 / 3) * (n : ℝ)) ^ 3 := by
          exact pow_le_pow_left₀ (by positivity) h1 3
        have h3 : ((4 / 3) * (n : ℝ)) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by
          nlinarith
        linarith
      have hstep : (n + 1) ^ 3 ≤ 3 * n ^ 3 := by
        exact_mod_cast hstep_real
      calc
        (n + 1) ^ 3 ≤ 3 * n ^ 3 := hstep
        _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (n + 1) := by ring

private lemma integer_prod_le_pow_three_of_sum_term (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) ≤ (3 : ℝ) ^ ((x : ℝ) / 3) := by
  have hcube_nat : x ^ 3 ≤ 3 ^ x := integer_prod_le_pow_three_of_sum_nat_cube_le_three_pow x
  have hcube : (x : ℝ) ^ 3 ≤ (3 : ℝ) ^ (x : ℝ) := by
    exact_mod_cast hcube_nat
  have hpow : ((3 : ℝ) ^ ((x : ℝ) / 3)) ^ (3 : ℕ) = (3 : ℝ) ^ (x : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) ((x : ℝ) / 3) 3]
    congr 1
    ring
  have hcube' : (x : ℝ) ^ 3 ≤ ((3 : ℝ) ^ ((x : ℝ) / 3)) ^ (3 : ℕ) := by
    rwa [hpow]
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) (by norm_num : (3:ℕ) ≠ 0)).mp hcube'

/-- Product of positive integers is bounded above by 3 to the power of one third of their sum. -/
theorem integer_prod_le_pow_three_of_sum {ι : Type*} [Fintype ι] (x : ι → ℕ) (hx : ∀ i, 1 ≤ x i) : (∏ i, (x i : ℝ)) ≤ (3 : ℝ) ^ ((∑ i, (x i : ℝ)) / 3) := by
  calc
    (∏ i, (x i : ℝ)) ≤ ∏ i, (3 : ℝ) ^ ((x i : ℝ) / 3) := by
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        exact integer_prod_le_pow_three_of_sum_term (x i) (hx i)
    _ = (3 : ℝ) ^ (∑ i, ((x i : ℝ) / 3)) := by
      rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 3)]
    _ = (3 : ℝ) ^ ((∑ i, (x i : ℝ)) / 3) := by
      congr 1
      rw [Finset.sum_div]

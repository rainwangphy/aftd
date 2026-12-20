import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# dyadic_step_from_higher_differences

Topic: elementary_number_theory   Node: a4a0cd810e8e

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Higher differences under doubling for the shift-four determinant of the three-term half-filter. See experiment 69731.

For any integer sequence f and natural numbers i,t with i at least t+1, suppose f(i+1) is congruent to three times f(i) modulo 128. Suppose also that for every h from two to 2^t, the h-th forward difference at i is divisible by 2^(6+min(i,h)). Then f(i+2^t) is congruent to (1+2^(t+1)) times f(i) modulo 2^(7+t).
-/

theorem dyadic_step_from_higher_differences (f : ℕ → ℤ) (i t : ℕ) (hi : t+1 ≤ i)
    (h1 : (128:ℤ) ∣ f (i+1) - 3*f i)
    (h : ∀ h : ℕ, 2 ≤ h → h ≤ 2^t →
        (2:ℤ)^(6 + min i h) ∣ (fwdDiff (1:ℕ))^[h] f i) :
    (2:ℤ)^(7+t) ∣ f (i+2^t) - (1+2^(t+1))*f i := by
  cases t with
  | zero =>
    have e1 : (2:ℤ)^(7+0) = 128 := by decide
    have e2 : 2^0 = 1 := rfl
    have e3 : (1+2^(0+1) : ℤ) = 3 := by decide
    rw [e1, e2, e3]
    exact h1
  | succ t =>
    let g := fun k : ℕ ↦ ((2^(t+1)).choose k : ℤ) * (fwdDiff (1:ℕ))^[k] f i
    have ht_eq : f (i + 2^(t+1)) = ∑ k ∈ Finset.range (2^(t+1) + 1), g k := by
      have h := shift_eq_sum_fwdDiff_iter (1:ℕ) f (2^(t+1)) i
      simp only [nsmul_eq_mul, mul_one] at h
      exact h
    have h_split : ∑ k ∈ Finset.range (2^(t+1) + 1), g k =
        g 0 + g 1 + ∑ k ∈ Finset.Ico 2 (2^(t+1) + 1), g k := by
      rw [Finset.range_eq_Ico]
      have h1 : 1 ≤ 2^(t+1) := Nat.one_le_two_pow
      have h_split' := (Finset.sum_Ico_consecutive g (by omega : 0 ≤ 2) (by omega : 2 ≤ 2^(t+1) + 1)).symm
      rw [h_split']
      have s1 : ∑ k ∈ Finset.Ico 0 2, g k = ∑ k ∈ Finset.Ico 0 1, g k + g 1 := Finset.sum_Ico_succ_top (by omega) g
      have s0 : ∑ k ∈ Finset.Ico 0 1, g k = g 0 := by
        have := Finset.sum_Ico_succ_top (by omega : 0 ≤ 0) g
        rw [Finset.Ico_self, Finset.sum_empty] at this
        exact this.trans (zero_add (g 0))
      rw [s1, s0]
    have h_sum01 : (2:ℤ)^(7+(t+1)) ∣ g 0 + g 1 - (1 + 2^(t+1+1)) * f i := by
      have hg0 : g 0 = f i := by
        simp only [g, Nat.choose_zero_right, Nat.cast_one, Function.iterate_zero, id_eq, one_mul]
      have hg1 : g 1 = (2:ℤ)^(t+1) * (f (i+1) - f i) := by
        simp only [g, Nat.choose_one_right, Nat.cast_pow, Nat.cast_ofNat, Function.iterate_one, fwdDiff]
      rw [hg0, hg1]
      have h_alg : f i + (2:ℤ)^(t+1) * (f (i+1) - f i) - (1 + 2^(t+1+1)) * f i =
          (2:ℤ)^(t+1) * (f (i+1) - 3 * f i) := by
        have : (2:ℤ)^(t+1+1) = (2:ℤ)^(t+1) * 2 := by rw [pow_succ', mul_comm]
        rw [this]
        ring
      rw [h_alg]
      have h128 : (128:ℤ) = (2:ℤ)^7 := by decide
      have h1' := h1
      rw [h128] at h1'
      have hdvd : (2:ℤ)^(t+1) * (2:ℤ)^7 ∣ (2^(t+1) : ℤ) * (f (i+1) - 3 * f i) := mul_dvd_mul_left ((2:ℤ)^(t+1)) h1'
      rw [← pow_add] at hdvd
      have : (t+1) + 7 = 7 + (t+1) := by omega
      rwa [this] at hdvd
    have h_higher : ∀ k ∈ Finset.Ico 2 (2^(t+1) + 1), (2:ℤ)^(7+(t+1)) ∣ g k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk2 : 2 ≤ k := hk.1
      have hkt : k ≤ 2^(t+1) := Nat.lt_succ_iff.mp hk.2
      have h_choose : 2 ^ ((t+1) - padicValNat 2 k) ∣ (2^(t+1)).choose k := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h_ne : k ≠ 0 := by omega
        have h_choose_ne : (2^(t+1)).choose k ≠ 0 := by
          rw [Nat.choose_ne_zero_iff]
          exact hkt
        have h_id : k * (2^(t+1)).choose k = 2^(t+1) * (2^(t+1) - 1).choose (k - 1) := by
          have h_sub1 : 2^(t+1) - 1 + 1 = 2^(t+1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
          have h_sub2 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
          have := Nat.add_one_mul_choose_eq (2^(t+1) - 1) (k - 1)
          rw [h_sub1, h_sub2] at this
          linarith
        have h_val := congr_arg (padicValNat 2) h_id
        rw [padicValNat.mul h_ne h_choose_ne,
            padicValNat.mul (by positivity) (by
              rw [Nat.choose_ne_zero_iff]
              omega),
            padicValNat_base_pow (by decide) (t+1)] at h_val
        rw [Nat.pow_dvd_iff_le_padicValNat (by decide) h_choose_ne]
        omega
      have h_choose_z : (2:ℤ) ^ ((t+1) - padicValNat 2 k) ∣ ((2^(t+1)).choose k : ℤ) := by
        exact_mod_cast h_choose
      have h_diff_z : (2:ℤ) ^ (6 + min i k) ∣ (fwdDiff (1:ℕ))^[k] f i := h k hk2 hkt
      have h_min : padicValNat 2 k + 1 ≤ min i k := by
        have h_pow_le : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have h_v_le_t : padicValNat 2 k ≤ t + 1 := by
          have : 2 ^ padicValNat 2 k ≤ 2 ^ (t+1) := h_pow_le.trans hkt
          rwa [pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at this
        have h_v_lt_k : padicValNat 2 k + 1 ≤ k := by
          have : padicValNat 2 k < 2 ^ padicValNat 2 k := Nat.lt_two_pow_self
          omega
        have h_v_le_i : padicValNat 2 k + 1 ≤ i := by omega
        exact le_min h_v_le_i h_v_lt_k
      have hdvd : (2:ℤ) ^ ((t+1) - padicValNat 2 k) * (2:ℤ) ^ (6 + min i k) ∣
          ((2^(t+1)).choose k : ℤ) * (fwdDiff (1:ℕ))^[k] f i := mul_dvd_mul h_choose_z h_diff_z
      rw [← pow_add] at hdvd
      have h_le : 7 + (t+1) ≤ (t+1) - padicValNat 2 k + (6 + min i k) := by
        have h_pow_le : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have h_v_le_t : padicValNat 2 k ≤ t + 1 := by
          have : 2 ^ padicValNat 2 k ≤ 2 ^ (t+1) := h_pow_le.trans hkt
          rwa [pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at this
        omega
      exact (pow_dvd_pow (2:ℤ) h_le).trans hdvd
    have h_sum_higher : (2:ℤ)^(7+(t+1)) ∣ ∑ k ∈ Finset.Ico 2 (2^(t+1) + 1), g k :=
      Finset.dvd_sum h_higher
    have h_comb : f (i + 2^(t+1)) - (1 + 2^(t+1+1)) * f i =
        (g 0 + g 1 - (1 + 2^(t+1+1)) * f i) + ∑ k ∈ Finset.Ico 2 (2^(t+1) + 1), g k := by
      rw [ht_eq, h_split]
      ring
    rw [h_comb]
    exact dvd_add h_sum01 h_sum_higher

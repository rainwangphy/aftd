import AFTD.Prelude
import AFTD.Kb.NumberTheory.DyadicStepFromHigherDifferences

/-!
# dyadic_step_from_three_bounds

Topic: elementary_number_theory   Node: b8a1c6f47211

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

For a function from the natural numbers to a commutative ring, let D be the forward difference with spacing two. Suppose f(i+2) is five times f(i) modulo 256. From i onward require D² and D⁴ divisible by 512 and 2048 respectively. At i require D^k divisible by 2^min(k,t+8) for 16≤k≤2^t. Then f(i+2^(t+1)) is (1+2^(t+2)) times f(i) modulo 2^(t+8).
-/

private theorem dyadic_step_from_three_bounds_aux_pow_dvd_choose
    (t k : ℕ) (hk0 : 1 ≤ k) (hkt : k ≤ 2^t) :
    (2:ℕ) ^ (t - padicValNat 2 k) ∣ (2^t).choose k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h_ne : k ≠ 0 := by omega
  have h_choose_ne : (2^t).choose k ≠ 0 := by
    rw [Nat.choose_ne_zero_iff]
    exact hkt
  have h_id : k * (2^t).choose k = 2^t * (2^t - 1).choose (k - 1) := by
    have h_sub1 : 2^t - 1 + 1 = 2^t := Nat.sub_add_cancel (Nat.one_le_two_pow)
    have h_sub2 : k - 1 + 1 = k := Nat.sub_add_cancel hk0
    have := Nat.add_one_mul_choose_eq (2^t - 1) (k - 1)
    rw [h_sub1, h_sub2] at this
    linarith
  have h_val := congr_arg (padicValNat 2) h_id
  have h_choose2_ne : (2^t - 1).choose (k - 1) ≠ 0 := by
    rw [Nat.choose_ne_zero_iff]
    omega
  rw [padicValNat.mul h_ne h_choose_ne,
      padicValNat.mul (by positivity) h_choose2_ne,
      padicValNat_base_pow (by decide : 1 < 2) t] at h_val
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) h_choose_ne]
  omega

private theorem dyadic_step_from_three_bounds_aux_tail_dvd
    {R : Type} [CommRing R] (f : ℕ → R) (i m : ℕ) (M : R)
    (hbase : ∀ j, i ≤ j → M ∣ (fwdDiff (2:ℕ))^[m] f j) :
    ∀ k, m ≤ k → ∀ j, i ≤ j → M ∣ (fwdDiff (2:ℕ))^[k] f j := by
  have hd : ∀ d : ℕ, ∀ j, i ≤ j → M ∣ (fwdDiff (2:ℕ))^[m + d] f j := by
    intro d
    induction d with
    | zero =>
        intro j hj
        simpa using hbase j hj
    | succ d ih =>
        intro j hj
        have hsucc : (fwdDiff (2:ℕ))^[m + (d + 1)] f j =
            ((fwdDiff (2:ℕ))^[m + d] f) (j + 2) -
              ((fwdDiff (2:ℕ))^[m + d] f) j := by
          rw [show m + (d + 1) = (m + d) + 1 by omega]
          simp [Function.iterate_succ_apply', fwdDiff]
        rw [hsucc]
        exact dvd_sub (ih (j + 2) (by omega)) (ih j hj)
  intro k hmk j hj
  have hk : m + (k - m) = k := Nat.add_sub_of_le hmk
  simpa [hk] using hd (k - m) j hj

theorem dyadic_step_from_three_bounds {R : Type} [CommRing R] (f : ℕ → R) (i t : ℕ)
    (h1 : (256:R) ∣ f (i+2)-5*f i)
    (h2 : ∀ j, i ≤ j → (512:R) ∣ (fwdDiff (2:ℕ))^[2] f j)
    (h4 : ∀ j, i ≤ j → (2048:R) ∣ (fwdDiff (2:ℕ))^[4] f j)
    (high : ∀ k : ℕ, 16 ≤ k → k ≤ 2^t →
      (2:R)^min k (t+8) ∣ (fwdDiff (2:ℕ))^[k] f i) :
    (2:R)^(t+8) ∣ f (i+2^(t+1)) - (1+2^(t+2))*f i := by
  let N := 2^t
  let g : ℕ → R := fun k => (N.choose k : R) * (fwdDiff (2:ℕ))^[k] f i
  have hN : 1 ≤ N := by simpa [N] using Nat.one_le_two_pow
  have h_eq : f (i + 2^(t+1)) = ∑ k ∈ Finset.range (N + 1), g k := by
    have h := shift_eq_sum_fwdDiff_iter (2:ℕ) f (2^t) i
    simpa [N, g, nsmul_eq_mul, pow_succ, mul_comm] using h
  have h_split : ∑ k ∈ Finset.range (N + 1), g k =
      g 0 + g 1 + ∑ k ∈ Finset.Ico 2 (N + 1), g k := by
    rw [Finset.range_eq_Ico]
    have h_split' := (Finset.sum_Ico_consecutive g (by omega : 0 ≤ 2) (by omega : 2 ≤ N + 1)).symm
    rw [h_split']
    have s1 : ∑ k ∈ Finset.Ico 0 2, g k = ∑ k ∈ Finset.Ico 0 1, g k + g 1 :=
      Finset.sum_Ico_succ_top (by omega) g
    have s0 : ∑ k ∈ Finset.Ico 0 1, g k = g 0 := by
      have := Finset.sum_Ico_succ_top (by omega : 0 ≤ 0) g
      rw [Finset.Ico_self, Finset.sum_empty] at this
      exact this.trans (zero_add (g 0))
    rw [s1, s0]
  have h_sum01 : (2:R)^(t+8) ∣ g 0 + g 1 - (1 + 2^(t+2)) * f i := by
    have hg0 : g 0 = f i := by
      simp [g]
    have hg1 : g 1 = (N : R) * (f (i+2) - f i) := by
      simp [g, fwdDiff]
    rw [hg0, hg1]
    have h_alg : f i + (N : R) * (f (i+2) - f i) - (1 + 2^(t+2)) * f i =
        (N : R) * (f (i+2) - 5 * f i) := by
      have hpow : (2:R)^(t+2) = (2:R)^t * 4 := by
        rw [pow_add]
        norm_num
      rw [hpow]
      have hcastN : (N : R) = (2:R)^t := by simp [N]
      rw [hcastN]
      ring
    rw [h_alg]
    have hcastN : (N : R) = (2:R)^t := by simp [N]
    rw [hcastN]
    have h1pow : (2:R)^8 ∣ f (i+2) - 5 * f i := by
      rw [show (2:R)^8 = (256:R) by norm_num]
      exact h1
    have hdvd := mul_dvd_mul_left ((2:R)^t) h1pow
    have hpowadd : (2:R)^t * (2:R)^8 = (2:R)^(t+8) := by rw [← pow_add]
    rwa [hpowadd] at hdvd
  have h512 : (2:R)^9 = (512:R) := by norm_num
  have h2048 : (2:R)^11 = (2048:R) := by norm_num
  have h2tail : ∀ j, i ≤ j → (2:R)^9 ∣ (fwdDiff (2:ℕ))^[2] f j := by
    intro j hj
    rw [h512]
    exact h2 j hj
  have h4tail : ∀ j, i ≤ j → (2:R)^11 ∣ (fwdDiff (2:ℕ))^[4] f j := by
    intro j hj
    rw [h2048]
    exact h4 j hj
  have tail2 := dyadic_step_from_three_bounds_aux_tail_dvd f i 2 ((2:R)^9) h2tail
  have tail4 := dyadic_step_from_three_bounds_aux_tail_dvd f i 4 ((2:R)^11) h4tail
  have choose_div : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (2:R)^(t - padicValNat 2 k) ∣ (N.choose k : R) := by
    intro k hk0 hkt
    have hnat : (2:ℕ)^(t - padicValNat 2 k) ∣ (2^t).choose k :=
      dyadic_step_from_three_bounds_aux_pow_dvd_choose t k hk0 (by simpa [N] using hkt)
    have hcast := Nat.cast_dvd_cast (α := R) hnat
    simpa [N] using hcast
  have hpow_exp_bound : ∀ v : ℕ, 4 ≤ v → v + 8 ≤ 2^v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        calc
          n + 1 + 8 = (n + 8) + 1 := by omega
          _ ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ n + 2 ^ n := by omega
          _ = 2 ^ (n + 1) := by ring
  have h_higher : ∀ k ∈ Finset.Ico 2 (N + 1), (2:R)^(t+8) ∣ g k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2 : 2 ≤ k := hk.1
    have hk0 : 1 ≤ k := by omega
    have hkt : k ≤ N := Nat.lt_succ_iff.mp hk.2
    have h_pow_le : 2 ^ padicValNat 2 k ≤ k :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h_v_le_t : padicValNat 2 k ≤ t := by
      have hle : 2 ^ padicValNat 2 k ≤ 2^t := h_pow_le.trans (by simpa [N] using hkt)
      exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hle
    have h_choose_dvd := choose_div k hk0 hkt
    have finish : ∀ B : ℕ, (2:R)^B ∣ (fwdDiff (2:ℕ))^[k] f i →
        t + 8 ≤ (t - padicValNat 2 k) + B → (2:R)^(t+8) ∣ g k := by
      intro B hdiff harith
      have hprod := mul_dvd_mul h_choose_dvd hdiff
      rw [← pow_add] at hprod
      have hmono : (2:R)^(t+8) ∣ (2:R)^((t - padicValNat 2 k) + B) :=
        pow_dvd_pow (2:R) harith
      have htrans := hmono.trans hprod
      simpa [g] using htrans
    by_cases hk3 : k ≤ 3
    · have hv1 : padicValNat 2 k ≤ 1 := by
        by_contra h
        have hv2 : 2 ≤ padicValNat 2 k := by omega
        have h4le : 2^2 ≤ 2^padicValNat 2 k :=
          pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hv2
        norm_num at h4le
        omega
      have hdiff : (2:R)^9 ∣ (fwdDiff (2:ℕ))^[k] f i :=
        tail2 k (by omega) i (le_refl i)
      apply finish 9 hdiff
      omega
    · by_cases hk15 : k ≤ 15
      · have hv3 : padicValNat 2 k ≤ 3 := by
          by_contra h
          have hv4 : 4 ≤ padicValNat 2 k := by omega
          have h16le : 2^4 ≤ 2^padicValNat 2 k :=
            pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hv4
          norm_num at h16le
          omega
        have hdiff : (2:R)^11 ∣ (fwdDiff (2:ℕ))^[k] f i :=
          tail4 k (by omega) i (le_refl i)
        apply finish 11 hdiff
        omega
      · have hk16 : 16 ≤ k := by omega
        have hdiff : (2:R)^min k (t+8) ∣ (fwdDiff (2:ℕ))^[k] f i :=
          high k hk16 (by simpa [N] using hkt)
        apply finish (min k (t+8)) hdiff
        have hv8k : padicValNat 2 k + 8 ≤ k := by
          by_cases hv4 : 4 ≤ padicValNat 2 k
          · exact (hpow_exp_bound (padicValNat 2 k) hv4).trans h_pow_le
          · omega
        have hv8t : padicValNat 2 k + 8 ≤ t + 8 := by omega
        have hv8min : padicValNat 2 k + 8 ≤ min k (t+8) := le_min hv8k hv8t
        omega
  have h_sum_higher : (2:R)^(t+8) ∣ ∑ k ∈ Finset.Ico 2 (N + 1), g k :=
    Finset.dvd_sum h_higher
  have h_comb : f (i + 2^(t+1)) - (1 + 2^(t+2)) * f i =
      (g 0 + g 1 - (1 + 2^(t+2)) * f i) +
        ∑ k ∈ Finset.Ico 2 (N + 1), g k := by
    rw [h_eq, h_split]
    ring
  rw [h_comb]
  exact dvd_add h_sum01 h_sum_higher

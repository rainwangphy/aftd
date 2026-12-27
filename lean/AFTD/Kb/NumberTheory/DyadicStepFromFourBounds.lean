import AFTD.Prelude
import AFTD.Kb.NumberTheory.DyadicStepFromThreeBounds
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# dyadic_step_from_four_bounds

Topic: elementary_number_theory   Node: 5ab5beced9d9

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Algebra for higher differences on a quadrupling ray. Follow the proof of dyadic_step_from_three_bounds. In the tail induction keep only points i+2*j. Use the binomial valuation bound on the intervals [2,3], [4,7], [8,15], [16,2^t].

For a commutative ring sequence f, write D for forward difference with spacing two. At natural i assume Df is 512 modulo 1024. On i+2j for every natural j assume D²f,D⁴f,D⁸f vanish modulo 2048,4096,8192 respectively. For natural t and 16≤k≤2^t assume D^k f(i) divisible by two to the power min(k,t+10). Then f(i+2^(t+1))−f(i) is 2^(t+9) modulo 2^(t+10).
-/

lemma dyadic_step_from_four_bounds_aux_tail_dvd {R : Type} [CommRing R] (f : ℕ → R) (i : ℕ) (m : ℕ) (C : R)
    (hC : ∀ j : ℕ, C ∣ (fwdDiff (2:ℕ))^[m] f (i + 2 * j)) :
    ∀ k : ℕ, m ≤ k → ∀ j : ℕ, C ∣ (fwdDiff (2:ℕ))^[k] f (i + 2 * j) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hC
  | succ n hn ih =>
    intro j
    rw [Function.iterate_succ_apply']
    change C ∣ (fwdDiff (2:ℕ))^[n] f (i + 2 * j + 2) - (fwdDiff (2:ℕ))^[n] f (i + 2 * j)
    have h1 : i + 2 * j + 2 = i + 2 * (j + 1) := by omega
    rw [h1]
    exact dvd_sub (ih (j + 1)) (ih j)

lemma dyadic_step_from_four_bounds_aux_choose_dvd (t k : ℕ) (hk0 : 1 ≤ k) (hkt : k ≤ 2^t) :
    2 ^ (t - padicValNat 2 k) ∣ (2^t).choose k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h_ne : k ≠ 0 := by omega
  have h_choose_ne : (2^t).choose k ≠ 0 := by
    rw [Nat.choose_ne_zero_iff]
    exact hkt
  have h_id : k * (2^t).choose k = 2^t * (2^t - 1).choose (k - 1) := by
    have h_sub1 : 2^t - 1 + 1 = 2^t := Nat.sub_add_cancel Nat.one_le_two_pow
    have h_sub2 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have := Nat.add_one_mul_choose_eq (2^t - 1) (k - 1)
    rw [h_sub1, h_sub2] at this
    linarith
  have h_val := congr_arg (padicValNat 2) h_id
  rw [padicValNat.mul h_ne h_choose_ne,
      padicValNat.mul (by positivity) (by
        rw [Nat.choose_ne_zero_iff]
        omega),
      padicValNat_base_pow (by decide) t] at h_val
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide) h_choose_ne]
  omega

lemma dyadic_step_from_four_bounds_aux_pow_exp_bound (v : ℕ) (hv : 4 ≤ v) : v + 10 ≤ 2^v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      n + 1 + 10 = (n + 10) + 1 := by omega
      _ ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem dyadic_step_from_four_bounds {R : Type} [CommRing R] (f : ℕ → R) (i t : ℕ)
    (h1 : (1024:R) ∣ f (i+2)-f i-512)
    (h2 : ∀ j : ℕ, (2048:R) ∣ (fwdDiff (2:ℕ))^[2] f (i+2*j))
    (h4 : ∀ j : ℕ, (4096:R) ∣ (fwdDiff (2:ℕ))^[4] f (i+2*j))
    (h8 : ∀ j : ℕ, (8192:R) ∣ (fwdDiff (2:ℕ))^[8] f (i+2*j))
    (high : ∀ k : ℕ, 16 ≤ k → k ≤ 2^t →
      (2:R)^min k (t+10) ∣ (fwdDiff (2:ℕ))^[k] f i) :
    (2:R)^(t+10) ∣ f (i+2^(t+1)) - f i - 2^(t+9) := by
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
  have h_sum01 : (2:R)^(t+10) ∣ g 0 + g 1 - f i - 2^(t+9) := by
    have hg0 : g 0 = f i := by
      simp [g]
    have hg1 : g 1 = (N : R) * (f (i+2) - f i) := by
      simp [g, fwdDiff]
    rw [hg0, hg1]
    have h_alg : f i + (N : R) * (f (i+2) - f i) - f i - 2^(t+9) =
        (N : R) * (f (i+2) - f i - 512) := by
      have hpow : (2:R)^(t+9) = (2:R)^t * 512 := by
        rw [pow_add]
        norm_num
      rw [hpow]
      have hcastN : (N : R) = (2:R)^t := by simp [N]
      rw [hcastN]
      ring
    rw [h_alg]
    have hcastN : (N : R) = (2:R)^t := by simp [N]
    rw [hcastN]
    have h1pow : (2:R)^10 ∣ f (i+2) - f i - 512 := by
      rw [show (2:R)^10 = (1024:R) by norm_num]
      exact h1
    have hdvd := mul_dvd_mul_left ((2:R)^t) h1pow
    have hpowadd : (2:R)^t * (2:R)^10 = (2:R)^(t+10) := by rw [← pow_add]
    rwa [hpowadd] at hdvd
  have h2048 : (2:R)^11 = (2048:R) := by norm_num
  have h4096 : (2:R)^12 = (4096:R) := by norm_num
  have h8192 : (2:R)^13 = (8192:R) := by norm_num
  have h2tail : ∀ j, (2:R)^11 ∣ (fwdDiff (2:ℕ))^[2] f (i + 2 * j) := by
    intro j
    rw [h2048]
    exact h2 j
  have h4tail : ∀ j, (2:R)^12 ∣ (fwdDiff (2:ℕ))^[4] f (i + 2 * j) := by
    intro j
    rw [h4096]
    exact h4 j
  have h8tail : ∀ j, (2:R)^13 ∣ (fwdDiff (2:ℕ))^[8] f (i + 2 * j) := by
    intro j
    rw [h8192]
    exact h8 j
  have tail2 := dyadic_step_from_four_bounds_aux_tail_dvd f i 2 ((2:R)^11) h2tail
  have tail4 := dyadic_step_from_four_bounds_aux_tail_dvd f i 4 ((2:R)^12) h4tail
  have tail8 := dyadic_step_from_four_bounds_aux_tail_dvd f i 8 ((2:R)^13) h8tail
  have choose_div : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (2:R)^(t - padicValNat 2 k) ∣ (N.choose k : R) := by
    intro k hk0 hkt
    have hnat : (2:ℕ)^(t - padicValNat 2 k) ∣ (2^t).choose k :=
      dyadic_step_from_four_bounds_aux_choose_dvd t k hk0 (by simpa [N] using hkt)
    have hcast := Nat.cast_dvd_cast (α := R) hnat
    simpa [N] using hcast
  have h_higher : ∀ k ∈ Finset.Ico 2 (N + 1), (2:R)^(t+10) ∣ g k := by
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
        t + 10 ≤ (t - padicValNat 2 k) + B → (2:R)^(t+10) ∣ g k := by
      intro B hdiff harith
      have hprod := mul_dvd_mul h_choose_dvd hdiff
      rw [← pow_add] at hprod
      have hmono : (2:R)^(t+10) ∣ (2:R)^((t - padicValNat 2 k) + B) :=
        pow_dvd_pow (2:R) harith
      have htrans := hmono.trans hprod
      simpa [g] using htrans
    by_cases hk3 : k ≤ 3
    · have hv1 : padicValNat 2 k ≤ 1 := by
        by_contra h
        have hv2 : 2 ≤ padicValNat 2 k := by omega
        have h4le : 2^2 ≤ 2^padicValNat 2 k :=
          pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hv2
        omega
      have hdiff : (2:R)^11 ∣ (fwdDiff (2:ℕ))^[k] f i := by
        have hdiff' := tail2 k (by omega) 0
        have hzero : i + 2 * 0 = i := by omega
        rwa [hzero] at hdiff'
      apply finish 11 hdiff
      omega
    · by_cases hk7 : k ≤ 7
      · have hv2 : padicValNat 2 k ≤ 2 := by
          by_contra h
          have hv3 : 3 ≤ padicValNat 2 k := by omega
          have h8le : 2^3 ≤ 2^padicValNat 2 k :=
            pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hv3
          omega
        have hdiff : (2:R)^12 ∣ (fwdDiff (2:ℕ))^[k] f i := by
          have hdiff' := tail4 k (by omega) 0
          have hzero : i + 2 * 0 = i := by omega
          rwa [hzero] at hdiff'
        apply finish 12 hdiff
        omega
      · by_cases hk15 : k ≤ 15
        · have hv3 : padicValNat 2 k ≤ 3 := by
            by_contra h
            have hv4 : 4 ≤ padicValNat 2 k := by omega
            have h16le : 2^4 ≤ 2^padicValNat 2 k :=
              pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hv4
            omega
          have hdiff : (2:R)^13 ∣ (fwdDiff (2:ℕ))^[k] f i := by
            have hdiff' := tail8 k (by omega) 0
            have hzero : i + 2 * 0 = i := by omega
            rwa [hzero] at hdiff'
          apply finish 13 hdiff
          omega
        · have hk16 : 16 ≤ k := by omega
          have hdiff : (2:R)^min k (t+10) ∣ (fwdDiff (2:ℕ))^[k] f i :=
            high k hk16 (by simpa [N] using hkt)
          apply finish (min k (t+10)) hdiff
          have hv10k : padicValNat 2 k + 10 ≤ k := by
            by_cases hv4 : 4 ≤ padicValNat 2 k
            · exact (dyadic_step_from_four_bounds_aux_pow_exp_bound (padicValNat 2 k) hv4).trans h_pow_le
            · omega
          have hv10t : padicValNat 2 k + 10 ≤ t + 10 := by omega
          have hv10min : padicValNat 2 k + 10 ≤ min k (t+10) := le_min hv10k hv10t
          omega
  have h_sum_higher : (2:R)^(t+10) ∣ ∑ k ∈ Finset.Ico 2 (N + 1), g k :=
    Finset.dvd_sum h_higher
  have h_comb : f (i + 2^(t+1)) - f i - 2^(t+9) =
      (g 0 + g 1 - f i - 2^(t+9)) +
        ∑ k ∈ Finset.Ico 2 (N + 1), g k := by
    rw [h_eq, h_split]
    ring
  rw [h_comb]
  exact dvd_add h_sum01 h_sum_higher

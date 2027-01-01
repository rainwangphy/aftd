import AFTD.Prelude
import AFTD.Kb.Tcs.TwoBlockSeqP
import AFTD.Kb.Tcs.TwoBlockSeqQ
import AFTD.Kb.Tcs.PeriodicAutocorrelation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_block_autocorrelation_slack_bound

Topic: combinatorics   Node: 2eafb701da5b

Provenance: helper lemma. scout/2612-48612-exact-book-ramsey-numbers-from-two-block-constructions-and.md:257

Let a and b be natural numbers with a non-zero (NeZero a) and a ≤ b. Let A : Finset (ZMod (a + b)) with (0 : ZMod (a + b)) ∉ A, and let B : Finset (ZMod (a + b)) with B.card = a. If the sum of the periodic autocorrelations periodic_autocorrelation (a + b) (two_block_seq_P (a + b) A) j + periodic_autocorrelation (a + b) (two_block_seq_Q (a + b) B) j ≤ 0 for all non-zero j : ZMod (a + b), then ((b : ℤ) - (a : ℤ))^2 + 3 * (2 * (A.card : ℤ) - ((a + b : ℕ) : ℤ) + 1)^2 ≤ 2 * ((a + b : ℕ) : ℤ) - 1.
-/

open Finset

theorem two_block_autocorrelation_slack_bound_two_block_seq_Q_sum (m : ℕ) [NeZero m] (B : Finset (ZMod m)) :
    ∑ j : ZMod m, two_block_seq_Q m B j = 2 * (B.card : ℤ) - (m : ℤ) := by
  unfold two_block_seq_Q
  rw [sum_ite]
  have h1 : univ.filter (fun x => x ∈ B) = B := by ext; simp
  have h2 : univ.filter (fun x => x ∉ B) = Bᶜ := by ext; simp
  rw [h1, h2]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hc := card_compl B
  rw [ZMod.card] at hc
  have h_le : B.card ≤ m := by
    have := card_le_univ B
    rwa [ZMod.card] at this
  omega

theorem two_block_autocorrelation_slack_bound_two_block_seq_Q_autocorr_zero (m : ℕ) [NeZero m] (B : Finset (ZMod m)) :
    periodic_autocorrelation m (two_block_seq_Q m B) 0 = m := by
  unfold periodic_autocorrelation two_block_seq_Q
  simp only [add_zero]
  have h (i : ZMod m) : (if i ∈ B then (1 : ℤ) else -1) * (if i ∈ B then 1 else -1) = 1 := by
    split_ifs <;> ring
  simp_rw [h]
  simp [ZMod.card]

theorem two_block_autocorrelation_slack_bound_two_block_seq_P_sum (m : ℕ) [NeZero m] (A : Finset (ZMod m)) (hA_zero : (0 : ZMod m) ∉ A) :
    ∑ j : ZMod m, two_block_seq_P m A j = 2 * (2 * (A.card : ℤ) - (m : ℤ) + 1) := by
  conv_lhs => rw [← insert_erase (mem_univ (0 : ZMod m))]
  rw [sum_insert (by simp)]
  have h0 : two_block_seq_P m A 0 = 2 * (A.card : ℤ) - (m : ℤ) + 1 := by
    unfold two_block_seq_P; simp
  rw [h0]
  have h_rest : ∑ j ∈ univ.erase (0 : ZMod m), two_block_seq_P m A j = 2 * (A.card : ℤ) - (m : ℤ) + 1 := by
    have hP (j : ZMod m) (hj : j ∈ univ.erase (0 : ZMod m)) :
        two_block_seq_P m A j = if j ∈ A then 1 else -1 := by
      unfold two_block_seq_P
      have : j ≠ 0 := mem_erase.mp hj |>.1
      simp [this]
    rw [sum_congr rfl hP]
    rw [sum_ite]
    have h1 : (univ.erase (0 : ZMod m)).filter (fun x => x ∈ A) = A := by
      ext x; simp [mem_erase]; intro hx; rintro rfl; exact hA_zero hx
    have h2 : (univ.erase (0 : ZMod m)).filter (fun x => x ∉ A) = (univ.erase (0 : ZMod m)) \ A := by
      ext x; simp
    rw [h1, h2]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
    have h_sub : A ⊆ univ.erase (0 : ZMod m) := by
      intro x hx
      simp [mem_erase]
      rintro rfl
      exact hA_zero hx
    have h_card_diff := card_sdiff_of_subset h_sub
    have h_card_erase : (univ.erase (0 : ZMod m)).card = m - 1 := by
      rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
    rw [h_card_erase] at h_card_diff
    have h_le : A.card ≤ m - 1 := by
      rw [← h_card_erase]
      exact card_le_card h_sub
    have hm : 1 ≤ m := NeZero.one_le
    omega
  omega

theorem two_block_autocorrelation_slack_bound_two_block_seq_P_autocorr_zero (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    periodic_autocorrelation m (two_block_seq_P m A) 0 =
    (2 * (A.card : ℤ) - (m : ℤ) + 1)^2 + (m : ℤ) - 1 := by
  unfold periodic_autocorrelation
  simp only [add_zero]
  conv_lhs => rw [← insert_erase (mem_univ (0 : ZMod m))]
  rw [sum_insert (by simp)]
  have h0 : (two_block_seq_P m A 0) * (two_block_seq_P m A 0) = (2 * (A.card : ℤ) - (m : ℤ) + 1)^2 := by
    unfold two_block_seq_P; simp; ring
  rw [h0]
  have h_rest : ∑ i ∈ univ.erase (0 : ZMod m), two_block_seq_P m A i * two_block_seq_P m A i = (m : ℤ) - 1 := by
    have hP (i : ZMod m) (hi : i ∈ univ.erase (0 : ZMod m)) :
        two_block_seq_P m A i * two_block_seq_P m A i = 1 := by
      unfold two_block_seq_P
      have : i ≠ 0 := mem_erase.mp hi |>.1
      rw [if_neg this]
      split_ifs <;> ring
    rw [sum_congr rfl hP, sum_const, nsmul_eq_mul, mul_one]
    have h_card_erase : (univ.erase (0 : ZMod m)).card = m - 1 := by
      rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
    rw [h_card_erase]
    have hm : 1 ≤ m := NeZero.one_le
    omega
  omega

theorem two_block_autocorrelation_slack_bound_sum_periodic_autocorrelation (m : ℕ) [NeZero m] (F : ZMod m → ℤ) :
    ∑ j : ZMod m, periodic_autocorrelation m F j = (∑ i : ZMod m, F i) ^ 2 := by
  unfold periodic_autocorrelation
  rw [sum_comm]
  have h (i : ZMod m) : ∑ j : ZMod m, F i * F (i + j) = F i * ∑ k : ZMod m, F k := by
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) F
  simp_rw [h]
  rw [← sum_mul]
  ring

/-- Sum of periodic autocorrelations of P and Q over non-zero shifts yields the slack inequality d^2 + 3r^2 ≤ 2(a+b) - 1. -/
theorem two_block_autocorrelation_slack_bound
    (a b : ℕ) [NeZero a] (hab : a ≤ b)
    (A : Finset (ZMod (a + b))) (hA_zero : (0 : ZMod (a + b)) ∉ A)
    (B : Finset (ZMod (a + b))) (hB : B.card = a)
    (h_crit : ∀ j : ZMod (a + b), j ≠ 0 →
      periodic_autocorrelation (a + b) (two_block_seq_P (a + b) A) j +
      periodic_autocorrelation (a + b) (two_block_seq_Q (a + b) B) j ≤ 0) :
    ((b : ℤ) - (a : ℤ))^2 + 3 * (2 * (A.card : ℤ) - ((a + b : ℕ) : ℤ) + 1)^2 ≤ 2 * ((a + b : ℕ) : ℤ) - 1 := by
  have : NeZero (a + b) := ⟨by have : a ≠ 0 := NeZero.ne a; omega⟩
  set P := two_block_seq_P (a + b) A
  set Q := two_block_seq_Q (a + b) B
  have hP_sum := two_block_autocorrelation_slack_bound_two_block_seq_P_sum (a + b) A hA_zero
  have hQ_sum := two_block_autocorrelation_slack_bound_two_block_seq_Q_sum (a + b) B
  rw [hB] at hQ_sum
  have hP0 := two_block_autocorrelation_slack_bound_two_block_seq_P_autocorr_zero (a + b) A
  have hQ0 := two_block_autocorrelation_slack_bound_two_block_seq_Q_autocorr_zero (a + b) B
  have h_split : ∑ j : ZMod (a + b), (periodic_autocorrelation (a + b) P j + periodic_autocorrelation (a + b) Q j) =
      (periodic_autocorrelation (a + b) P 0 + periodic_autocorrelation (a + b) Q 0) +
      ∑ j ∈ univ.erase (0 : ZMod (a + b)), (periodic_autocorrelation (a + b) P j + periodic_autocorrelation (a + b) Q j) := by
    conv_lhs => rw [← insert_erase (mem_univ (0 : ZMod (a + b)))]
    rw [sum_insert (by simp)]
  have h_nonpos : ∑ j ∈ univ.erase (0 : ZMod (a + b)),
      (periodic_autocorrelation (a + b) P j + periodic_autocorrelation (a + b) Q j) ≤ 0 := by
    apply sum_nonpos
    intro x hx
    exact h_crit x (mem_erase.mp hx |>.1)
  have h_sum_total : ∑ j : ZMod (a + b), (periodic_autocorrelation (a + b) P j + periodic_autocorrelation (a + b) Q j) =
      (∑ i : ZMod (a + b), P i)^2 + (∑ i : ZMod (a + b), Q i)^2 := by
    rw [sum_add_distrib,
      two_block_autocorrelation_slack_bound_sum_periodic_autocorrelation,
      two_block_autocorrelation_slack_bound_sum_periodic_autocorrelation]
  have h_le : (∑ i : ZMod (a + b), P i)^2 + (∑ i : ZMod (a + b), Q i)^2 ≤
      periodic_autocorrelation (a + b) P 0 + periodic_autocorrelation (a + b) Q 0 := by
    linarith
  rw [hP_sum, hQ_sum, hP0, hQ0] at h_le
  set r := 2 * (A.card : ℤ) - ((a + b : ℕ) : ℤ) + 1
  set d := (b : ℤ) - (a : ℤ)
  have hd_sq : (2 * (a : ℤ) - ((a + b : ℕ) : ℤ))^2 = d^2 := by
    push_cast; ring
  have hr_sq : (2 * (2 * (A.card : ℤ) - ((a + b : ℕ) : ℤ) + 1))^2 = 4 * r^2 := by ring
  nlinarith

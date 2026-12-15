import AFTD.Prelude

/-!
# op3583_guard_bits

Topic: combinatorics   Node: 49e89dc26ef9

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

If s marks bit 159 of each of the first M blocks of 160 bits, and n has no bits in common with s, each indicated partial residue of n is below half its modulus.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_guard_bits (n M s : ℕ)
    (hms : s*(2^160-1) = 2^159*((2^160)^M-1))
    (h : n &&& s = 0) (i : ℕ) (hi : i < M) :
    n % ((2^160)^(i+1)) < 2^159 * (2^160)^i := by
  let B : ℕ := 2^160
  let S (m : ℕ) := ∑ j ∈ range m, 2^159*B^j
  have hb : 1 < B := by unfold B; decide
  have eq (m : ℕ) : S m * (B-1) = 2^159 * (B^m - 1) := by
    unfold S
    rw [← mul_sum,mul_assoc,geom_sum_mul_of_one_le hb.le]
  have hs : s = S M := Nat.eq_of_mul_eq_mul_right (by omega : 0 < B-1)
    (hms.trans (eq M).symm)
  have low (j : ℕ) : S j < B^j := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have hb' : 2^159+1 ≤ B := by unfold B; decide
      unfold S at *
      rw [sum_range_succ,pow_succ' B j]
      exact lt_of_lt_of_le (Nat.add_lt_add_right ih _)
        (by simpa only [add_mul,one_mul,add_comm] using Nat.mul_le_mul_right (B^j) hb')
  have test (m : ℕ) (hm : i < m) : (S m).testBit (159+160*i) = true := by
    induction m,hm using Nat.le_induction with
    | base =>
      unfold S
      rw [sum_range_succ,add_comm,show (2:ℕ)^159 * B^i = 2^(159+160*i) by
        unfold B; rw [pow_add,pow_mul], Nat.testBit_two_pow_add_eq]
      have hl : S i < 2^(159+160*i) := (low i).trans_le
        (by unfold B; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
      change (!(S i).testBit (159 + 160*i)) = true
      rw [Nat.testBit_lt_two_pow hl]; rfl
    | succ m hm ih =>
      unfold S at *
      rw [sum_range_succ,add_comm,show (2:ℕ)^159 * B^m = 2^(159+160*m) by
        unfold B; rw [pow_add,pow_mul], Nat.testBit_two_pow_add_gt (by omega)]
      exact ih
  have ha := congrArg (fun x : ℕ => x.testBit (159+160*i)) h
  rw [hs] at ha
  simp only [Nat.testBit_and,test M hi,Bool.and_true,Nat.zero_testBit] at ha
  rw [show (2^160:ℕ)^(i+1) = 2^(159+160*i+1) by rw [← pow_mul]; congr 1; omega,
    show (2:ℕ)^159*(2^160)^i = 2^(159+160*i) by rw [pow_add,pow_mul]]
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [Nat.testBit_mod_two_pow]
  by_cases h' : j = 159+160*i
  · simp [h',ha]
  simp [show ¬ j < 159+160*i+1 by omega]

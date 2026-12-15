import AFTD.Prelude

/-!
# op3583_small_digits

Topic: combinatorics   Node: 5ffb380c1c62

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

For a sum of fewer than 2^159 powers of 2^160, every base-2^160 digit counts occurrences of the corresponding exponent and each partial residue is less than half the modulus.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_small_digits {ι : Type} [Fintype ι] (e : ι → ℕ)
    (hm : Fintype.card ι < 2^159) (i : ℕ) :
    let B : ℕ := 2^160
    let r := (∑ j, B^(e j)) % (B^(i+1))
    r < 2^159 * B^i ∧ r / B^i = (univ.filter (fun j => e j = i)).card := by
  classical
  intro B r
  have hb : 1 < B := by unfold B; decide
  have hp : 0 < B^i := by positivity
  let g := fun j => (B^e j) % (B^(i+1))
  have hg (j : ι) : g j ≤ B^i := by
    rcases Nat.lt_or_ge i (e j) with hj|hj
    · simp [g,Nat.mod_eq_zero_of_dvd (pow_dvd_pow B hj)]
    exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by omega) hj)
  have hsum : ∑ j, g j < 2^159 * B^i := by
    calc
      _ ≤ ∑ _j : ι, B^i := sum_le_sum (fun j _ => hg j)
      _ = Fintype.card ι * B^i := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hm hp
  have hr : r = ∑ j, g j := by
    unfold r
    rw [sum_nat_mod]
    exact Nat.mod_eq_of_lt (hsum.trans_le (by rw [pow_succ' B i]; exact Nat.mul_le_mul_right _ (by unfold B; decide)))
  rw [hr]
  refine ⟨hsum,?_⟩
  let s := univ.filter (fun j => e j = i)
  have htop : ∑ j ∈ s, g j = s.card * B^i := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    rw [show g j = (B^e j) % (B^(i+1)) from rfl,(mem_filter.mp hj).2,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hb (Nat.lt_succ_self _))]
  have hl : ∑ j ∈ univ \ s, g j < B^i := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    rw [sum_mul]
    calc
      _ ≤ ∑ _j ∈ univ \ s, B^i := by
        apply sum_le_sum
        intro j hj
        have hne : e j ≠ i := by simpa [s] using (mem_sdiff.mp hj).2
        rcases lt_or_gt_of_ne hne with h|h
        · exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans
            (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) h)
        simp [g,Nat.mod_eq_zero_of_dvd (pow_dvd_pow B h)]
      _ = (univ \ s).card * B^i := by simp
      _ < _ := by
        rw [mul_comm (B^i) B]
        exact Nat.mul_lt_mul_of_pos_right ((card_le_univ _).trans_lt
          (hm.trans (by unfold B; decide))) hp
  rw [← sum_sdiff (subset_univ s),htop,mul_comm s.card,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add]

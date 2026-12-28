import AFTD.Prelude

/-!
# anti_ramsey_partition_binomial_gap

Topic: combinatorics   Node: caecbda6078e

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

For r at least 840 the middle-layer star size dominates the one-third layer multiplied by 100 r⁵.
-/

namespace ARGap
open Finset

/-- Retain just the one-third term of the expansion of (1+2)^r.
Cubing clears the rounding in the exponent. -/
lemma third (r : ℕ) : 4^r * r.choose (r/3) ^ 3 ≤ 27^r := by
  have a : 2^(r-r/3) * r.choose (r/3) ≤ 3^r := by
    calc
      _ ≤ ∑ j ∈ range (r+1), 2^(r-j) * r.choose j :=
        single_le_sum (f := fun j => 2^(r-j) * r.choose j) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (show r/3 < r+1 by omega))
      _ = 3^r := by simpa using (add_pow (1:ℕ) 2 r).symm
  have b : 4^r ≤ (2^(r-r/3))^3 := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^(r-r/3))^3 * r.choose (r/3) ^ 3 := Nat.mul_le_mul_right _ b
    _ = (2^(r-r/3) * r.choose (r/3))^3 := (mul_pow _ _ _).symm
    _ ≤ (3^r)^3 := Nat.pow_le_pow_left a 3
    _ = 27^r := by rw [← pow_mul,mul_comm r,pow_mul]; rfl

/-- The larger central index still maximises the whole row.
Passing to the preceding row at this index costs a factor at most three. -/
lemma central (r : ℕ) (hr : 2 ≤ r) :
    2^r ≤ 3*(r+1)*(r-1).choose ((r+1)/2) := by
  have eq : r.choose (r/2) = r.choose ((r+1)/2) :=
    Nat.choose_symm_of_eq_add (by omega)
  have cut : r.choose ((r+1)/2) ≤ 3 * (r-1).choose ((r+1)/2) := by
    have e := Nat.choose_mul_succ_eq (r-1) ((r+1)/2)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r - (r+1)/2 by omega)
    rw [← e]
    calc
      _ ≤ (r-1).choose ((r+1)/2) * (3 * (r - (r+1)/2)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by simp only [mul_left_comm, mul_comm]
  calc
    2^r = ∑ j ∈ range (r+1), r.choose j := (Nat.sum_range_choose r).symm
    _ ≤ ∑ _j ∈ range (r+1), r.choose (r/2) :=
      sum_le_sum fun j _ => Nat.choose_le_middle j r
    _ = (r+1) * r.choose ((r+1)/2) := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,eq]
    _ ≤ (r+1) * (3 * (r-1).choose ((r+1)/2)) := Nat.mul_le_mul_left _ cut
    _ = _ := by simp only [mul_left_comm, mul_comm]

set_option maxHeartbeats 950000 in
lemma growth (r : ℕ) (hr : 840 ≤ r) :
    300^3 * (r+1)^18 * 27^r ≤ 32^r := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have a := Nat.pow_le_pow_left (show 120*(r+2) ≤ 121*(r+1) by omega) 18
    rw [mul_pow,mul_pow] at a
    have b : (121:ℕ)^18 * 27 ≤ 120^18 * 32 := by decide +kernel
    have c : (r+2)^18 * 27 ≤ (r+1)^18 * 32 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (120:ℕ)^18 by positivity)
      calc
        _ = 120^18 * (r+2)^18 * 27 := by simp only [mul_left_comm, mul_assoc, mul_comm]
        _ ≤ 121^18 * (r+1)^18 * 27 := Nat.mul_le_mul_right _ a
        _ = (r+1)^18 * (121^18 * 27) := by simp only [mul_left_comm, mul_comm]
        _ ≤ (r+1)^18 * (120^18 * 32) := Nat.mul_le_mul_left _ b
        _ = _ := by simp only [mul_assoc, mul_comm]
    change 300^3 * (r+2)^18 * 27^(r+1) ≤ 32^(r+1)
    rw [pow_succ 27,pow_succ 32]
    calc
      _ = 300^3 * 27^r * ((r+2)^18 * 27) := by simp only [mul_left_comm, mul_assoc, mul_comm]
      _ ≤ 300^3 * 27^r * ((r+1)^18 * 32) := Nat.mul_le_mul_left _ c
      _ = 300^3 * (r+1)^18 * 27^r * 32 := by simp only [mul_left_comm, mul_assoc, mul_comm]
      _ ≤ 32^r * 32 := Nat.mul_le_mul_right _ ih

end ARGap

theorem anti_ramsey_partition_binomial_gap (r : ℕ) (hr : 840 ≤ r) :
    100 * r^5 * r.choose (r/3) ≤ (r-1).choose ((r+1)/2) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*(r+1) by positivity)
  apply le_trans _ (ARGap.central r (by omega))
  have p : 3*(r+1)*(100*r^5*r.choose (r/3)) ≤
      (300*(r+1)^6)*r.choose (r/3) := by
    calc
      _ ≤ 3*(r+1)*(100*(r+1)^5*r.choose (r/3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) 5)))
      _ = _ := by ring
  apply le_trans p
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^r by positivity)
  calc
    _ = (300*(r+1)^6)^3 * (4^r * r.choose (r/3)^3) := by rw [mul_pow,mul_left_comm]
    _ ≤ (300*(r+1)^6)^3 * 27^r := Nat.mul_le_mul_left _ (ARGap.third r)
    _ = 300^3 * (r+1)^18 * 27^r := by rw [mul_pow,← pow_mul]
    _ ≤ 32^r := ARGap.growth r hr
    _ = 4^r * (2^r)^3 := by rw [← pow_mul,mul_comm r, pow_mul,← mul_pow]; rfl

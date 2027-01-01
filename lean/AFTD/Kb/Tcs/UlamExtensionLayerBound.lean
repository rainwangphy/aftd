import AFTD.Prelude

/-!
# ulam_extension_layer_bound

Topic: combinatorics   Node: 4e1dbe84cbda

Provenance: helper lemma. IN-3898. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6 Problem 2. Helper for ulam_cross_extension_deficit. Pair complementary layers up to height L+1−P. Charge any excess separately according to which of the two sides overflow.

For m entries on each side with individual upper bound L and positive totals, suppose every pair of nonempty positive superlevel sets of thresholds summing to more than L+1−P has total size at most m+1−r. If 2 ≤ r < m, 1 ≤ P ≤ L, either L=1 or P ≥ r, and rP ≤ (r−1)L+1, then the combined mass is at most mL+1−rP.
-/

namespace UFibre
open Finset

private def layer (m : ℕ) (A : ℕ → ℕ) (j : ℕ) :=
  ((range m).filter fun i => j+1 ≤ A i).card

private lemma layer_mass {m H Q : ℕ} (A : ℕ → ℕ)
    (cap : ∀ i ∈ range m, A i ≤ H+Q) :
    (∑ i ∈ range m, A i) ≤ (∑ j ∈ range H, layer m A j) + layer m A H * Q := by
  have h : (∑ j ∈ range H, layer m A j) = ∑ i ∈ range m, min H (A i) := by
    simp only [layer, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    have e : ((range H).filter fun j => j+1 ≤ A i) = range (min H (A i)) := by
      ext j
      simp only [mem_filter, mem_range, lt_min_iff]
      omega
    rw [e, card_range]
  rw [h, layer, card_filter, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := cap i hi
  split <;> simp only [one_mul, zero_mul] <;> omega

end UFibre
open UFibre Finset

theorem ulam_extension_layer_bound {m L r P : ℕ} (A B : ℕ → ℕ) (r2 : 2 ≤ r) (mr : r+1 ≤ m)
    (pl : P ≤ L) (pp : 0 < P) (aux : L = 1 ∨ r ≤ P) (gap : r*P ≤ (r-1)*L+1)
    (ca : ∀ i ∈ range m, A i ≤ L) (cb : ∀ i ∈ range m, B i ≤ L)
    (na : ∃ i ∈ range m, 0 < A i) (nb : ∃ i ∈ range m, 0 < B i)
    (cut : ∀ u v : ℕ, 0 < u → 0 < v → L + 1 < u+v+P →
      ((range m).filter fun i => u ≤ A i).Nonempty →
      ((range m).filter fun i => v ≤ B i).Nonempty →
      ((range m).filter fun i => u ≤ A i).card +
        ((range m).filter fun i => v ≤ B i).card + r ≤ m+1) :
    (∑ i ∈ range m, A i) + (∑ i ∈ range m, B i) + r*P ≤ m*L+1 := by
  let Q := P-1
  let H := L-Q
  have pq : P = Q+1 := by unfold Q; omega
  have lh : L = H+Q := by unfold H; omega
  have hp : 0 < H := by omega
  have a0 : 0 < layer m A 0 := by
    obtain ⟨i,hi,h⟩ := na
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  have b0 : 0 < layer m B 0 := by
    obtain ⟨i,hi,h⟩ := nb
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  have mono (C : ℕ → ℕ) {j : ℕ} (hj : j ≤ H) : layer m C H ≤ layer m C j := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  have c (i j : ℕ) (ij : H ≤ i+j+1)
      (ai : 0 < layer m A i) (bj : 0 < layer m B j) :
      layer m A i + layer m B j + r ≤ m+1 := by
    exact cut (i+1) (j+1) (by omega) (by omega) (by omega)
      (card_pos.mp ai) (card_pos.mp bj)
  let s (i : ℕ) := if 0 < layer m A i ∧ 0 < layer m B (H-1-i) then r-1 else 0
  have point (i : ℕ) (hi : i ∈ range H) :
      layer m A i + layer m B (H-1-i) + s i ≤ m := by
    have il := mem_range.mp hi
    have bound (C : ℕ → ℕ) (j : ℕ) : layer m C j ≤ m := by
      unfold layer
      exact (card_filter_le _ _).trans (card_range m).le
    unfold s
    split
    · next h => have := c i (H-1-i) (by omega) h.1 h.2; omega
    · have := bound A i
      have := bound B (H-1-i)
      omega
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_range_reflect (layer m B), sum_const,
    card_range, smul_eq_mul] at total
  have save (i : ℕ) (hi : i < H)
      (ai : 0 < layer m A i) (bj : 0 < layer m B (H-1-i)) :
      r-1 ≤ ∑ k ∈ range H, s k := by
    have h := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    rwa [show s i = r-1 from if_pos ⟨ai,bj⟩] at h
  have budget : (layer m A H + layer m B H)*Q + r*P ≤
      m*Q + (∑ k ∈ range H, s k) + 1 := by
    by_cases ea : 0 < layer m A H
    · by_cases eb : 0 < layer m B H
      · have full : (∑ k ∈ range H, s k) = H*(r-1) := by
          calc
            _ = ∑ _k ∈ range H, (r-1) := by
              refine sum_congr rfl fun i hi => ?_
              exact if_pos ⟨ea.trans_le (mono A (mem_range.mp hi).le),
                eb.trans_le (mono B (by omega))⟩
            _ = _ := by rw [sum_const, card_range, smul_eq_mul]
        have h := c H H (by omega) ea eb
        have pay := Nat.mul_le_mul_right Q
          (show layer m A H + layer m B H + (r-1) ≤ m by omega)
        rw [Nat.add_mul] at pay
        rw [lh, Nat.mul_add, Nat.mul_comm (r-1) H] at gap
        omega
      · have h := c H 0 (by omega) ea b0
        have pay := Nat.mul_le_mul_right Q
          (show layer m A H + layer m B H + r ≤ m by omega)
        rw [Nat.add_mul] at pay
        have hs := save (H-1) (by omega) (ea.trans_le (mono A (by omega)))
          (by simpa using b0)
        rw [pq, Nat.mul_add, Nat.mul_one]
        omega
    · by_cases eb : 0 < layer m B H
      · have h := c 0 H (by omega) a0 eb
        have pay := Nat.mul_le_mul_right Q
          (show layer m A H + layer m B H + r ≤ m by omega)
        rw [Nat.add_mul] at pay
        have hs := save 0 hp a0 (eb.trans_le (mono B (by omega)))
        rw [pq, Nat.mul_add, Nat.mul_one]
        omega
      · rw [show layer m A H + layer m B H = 0 by omega, zero_mul, zero_add]
        rcases aux with e|le
        · have hs := save 0 hp a0 (by rw [show H-1-0 = 0 by omega]; exact b0)
          rw [show P = 1 by omega, Nat.mul_one]
          omega
        · have pay := Nat.mul_le_mul_right Q mr
          rw [Nat.add_mul, one_mul] at pay
          rw [pq, Nat.mul_add, Nat.mul_one]
          omega
  have a := layer_mass (H:=H) (Q:=Q) A (by rw [← lh]; exact ca)
  have b := layer_mass (H:=H) (Q:=Q) B (by rw [← lh]; exact cb)
  rw [Nat.add_mul] at budget
  rw [lh, Nat.mul_add, Nat.mul_comm m H]
  omega

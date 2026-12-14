import AFTD.Prelude

/-!
# op3440_rooted_capacity_reserve

Topic: graphs   Node: 06bc0c9b5207

Provenance: helper lemma. Campaign on OP-3440, arXiv:2612.14683, Conjecture 1. Refine op3440_cycle_length_by_gaps by using both incident sites and charging a free end once.

Let S,Y be finite sets with |S|<k≤|Y|. If nonnegative integer scores W are at least b on Y and at most b on S outside Y, then the sum of W+1 on Y exceeds or equals the corresponding sum on S plus (|Y|+1−k)(b+1).
-/

open Finset in
theorem op3440_rooted_capacity_reserve {V : Type*} [DecidableEq V]
    (S Y : Finset V) (k b : ℕ) (hs : S.card < k) (hy : k ≤ Y.card)
    (W : V → ℕ) (hin : ∀ x ∈ Y, b ≤ W x) (hout : ∀ x ∈ S, x ∉ Y → W x ≤ b) :
    (∑ x ∈ S, (W x+1)) + (Y.card+1-k)*(b+1) ≤ ∑ x ∈ Y, (W x+1) := by
  have hb : ∑ x ∈ S \ Y, (W x+1) ≤ ∑ _x ∈ S \ Y, (b+1) :=
    sum_le_sum fun x h => Nat.add_le_add_right (hout x (mem_sdiff.mp h).1 (mem_sdiff.mp h).2) 1
  have hc : ∑ _x ∈ Y \ S, (b+1) ≤ ∑ x ∈ Y \ S, (W x+1) :=
    sum_le_sum fun x h => Nat.add_le_add_right (hin x (mem_sdiff.mp h).1) 1
  rw [sum_const,smul_eq_mul] at hb hc
  have he : (S \ Y).card + (Y.card+1-k) ≤ (Y \ S).card := by
    have h1 := card_sdiff_add_card_inter S Y
    have h2 := card_sdiff_add_card_inter Y S
    rw [inter_comm] at h2
    omega
  have hm := Nat.mul_le_mul_right (b+1) he
  rw [add_mul] at hm
  have h1 := sum_inter_add_sum_sdiff S Y (fun x => W x + 1)
  have h2 := sum_inter_add_sum_sdiff Y S (fun x => W x + 1)
  rw [inter_comm] at h2
  omega

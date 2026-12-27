import AFTD.Prelude

/-!
# balanced_chain_many_pairs

Topic: combinatorics   Node: bbd2e68b5e6b

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Among at least 2N positions in a row of N groups of length 2H with H positive, at least N/(2H) groups have two selected positions.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_many_pairs {N H : ℕ} (hp : 0 < H) (J : Finset ℕ)
    (sub : J ⊆ range (2*H*N)) (big : 2*N ≤ J.card) :
    ∃ I ⊆ range N, N ≤ I.card * (2*H) ∧ ∀ i ∈ I, ∃ s ∈ J, ∃ t ∈ J,
      2*H*i ≤ s ∧ s < t ∧ t < 2*H*(i+1) := by
  have h : 0 < 2*H := by omega
  let q (x : ℕ) := x / (2*H)
  let X (i : ℕ) := J.filter (fun x => q x = i)
  let I := (range N).filter (fun i => 1 < (X i).card)
  have maps (x : ℕ) (hx : x ∈ J) : q x ∈ range N := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul h).mpr
    rw [Nat.mul_comm N]
    exact mem_range.mp (sub hx)
  have cover (i : ℕ) : X i ⊆ Ico (2*H*i) (2*H*(i+1)) := by
    intro x hx
    have eq : x / (2*H) = i := (mem_filter.mp hx).2
    apply mem_Ico.mpr
    constructor
    · rw [Nat.mul_comm (2*H)]
      exact (Nat.le_div_iff_mul_le h).mp eq.ge
    · rw [Nat.mul_comm (2*H)]
      exact (Nat.div_lt_iff_lt_mul h).mp (by omega)
  have cap (i : ℕ) : (X i).card ≤ 2*H := by
    apply (card_le_card (cover i)).trans
    rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
  have count : J.card ≤ N + I.card * (2*H) := by
    have eq : ∑ i ∈ range N, (X i).card = J.card := by
      unfold X
      rw [sum_card_fiberwise_eq_card_filter J (range N) q, filter_true_of_mem maps]
    calc
      J.card = ∑ i ∈ range N, (X i).card := eq.symm
      _ ≤ ∑ i ∈ range N, (1 + if 1 < (X i).card then 2*H else 0) := by
        apply sum_le_sum
        intro i _
        have := cap i
        split <;> omega
      _ = N + I.card * (2*H) := by
        unfold I
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
          smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨I, filter_subset _ _, by omega, ?_⟩
  intro i hi
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (mem_filter.mp hi).2
  have jx : x ∈ J := (mem_filter.mp hx).1
  have jy : y ∈ J := (mem_filter.mp hy).1
  have ax := mem_Ico.mp (cover i hx)
  have ay := mem_Ico.mp (cover i hy)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨x,jx,y,jy,ax.1,lt,ay.2⟩
  · exact ⟨y,jy,x,jx,ay.1,gt,ax.2⟩

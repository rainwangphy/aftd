import AFTD.Prelude

/-!
# balanced_chain_block_error

Topic: combinatorics   Node: 98e21fa1287c

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Consider b disjoint t-element blocks with representatives. Assume at most k exceptional blocks, with at most t/b labels differing in membership in A from the representative in each remaining block. For any subcollection J, the size of the intersection of A with their union differs from t times the number of representatives in A in J by at most (k+1)t.
-/

open Finset in

theorem balanced_chain_block_error {α : Type} [DecidableEq α]
    (b k t : ℕ) (J : Finset ℕ) (B : ℕ → Finset α) (r : ℕ → α)
    (hJ : J ⊆ Finset.range b)
    (dis : ∀ i < b, ∀ j < b, i ≠ j → Disjoint (B i) (B j))
    (sizes : ∀ i < b, (B i).card = t) (A : Finset α) (bad : Finset ℕ)
    (small : bad.card ≤ k)
    (good : ∀ i < b, i ∉ bad →
      b * ((B i).filter (fun x => ¬ (x ∈ A ↔ r i ∈ A))).card ≤ t) :
    let u := (A ∩ J.biUnion B).card
    let v := (J.filter (fun j => r j ∈ A)).card * t
    u ≤ v + (k+1)*t ∧ v ≤ u + (k+1)*t := by
  let E (i : ℕ) := ((B i).filter (fun x => ¬ (x ∈ A ↔ r i ∈ A))).card
  let W (i : ℕ) := if r i ∈ A then t else 0
  have idx (i : ℕ) (hi : i ∈ J) : i < b := mem_range.mp (hJ hi)
  have bound (i : ℕ) (hi : i ∈ J) : E i ≤ (if i ∈ bad then t else 0) + t/b := by
    have ib := idx i hi
    by_cases h : i ∈ bad
    · rw [if_pos h]
      have e : E i ≤ t := (card_filter_le _ _).trans_eq (sizes i ib)
      exact e.trans (Nat.le_add_right _ _)
    · rw [if_neg h, zero_add, Nat.le_div_iff_mul_le (by omega : 0 < b), Nat.mul_comm]
      exact good i ib h
  have total : ∑ i ∈ J, E i ≤ (k+1)*t := by
    have few : (J.filter (fun i => i ∈ bad)).card ≤ k :=
      (card_le_card (show J.filter (fun i => i ∈ bad) ⊆ bad from
        fun _ hi => (mem_filter.mp hi).2)).trans small
    have cnt : J.card ≤ b := (card_le_card hJ).trans_eq (card_range _)
    calc
      _ ≤ ∑ i ∈ J, ((if i ∈ bad then t else 0) + t/b) := sum_le_sum bound
      _ = (J.filter (fun i => i ∈ bad)).card*t + J.card*(t/b) := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [sum_const, smul_eq_mul]
      _ ≤ k*t + t := Nat.add_le_add (Nat.mul_le_mul_right t few)
        ((Nat.mul_le_mul_right _ cnt).trans (Nat.mul_div_le _ _))
      _ = _ := (Nat.succ_mul _ _).symm
  have compare (i : ℕ) (hi : i ∈ J) :
      (A ∩ B i).card ≤ W i + E i ∧ W i ≤ (A ∩ B i).card + E i := by
    by_cases h : r i ∈ A
    · have eq : (A ∩ B i).card + E i = t := by
        simpa [E, h, filter_mem_eq_inter, inter_comm, sizes i (idx i hi)] using
          card_filter_add_card_filter_not (s := B i) (fun x => x ∈ A)
      have hw : W i = t := if_pos h
      omega
    · have eq : E i = (A ∩ B i).card := by
        simp [E, h, filter_mem_eq_inter, inter_comm]
      have hw : W i = 0 := if_neg h
      omega
  have ueq : (A ∩ J.biUnion B).card = ∑ i ∈ J, (A ∩ B i).card := by
    rw [inter_biUnion]
    apply card_biUnion
    intro i hi j hj ne
    exact disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (dis i (idx i hi) j (idx j hj) ne))
  have veq : (J.filter (fun j => r j ∈ A)).card * t = ∑ i ∈ J, W i := by
    unfold W
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul]
  dsimp only
  rw [ueq, veq]
  have upper := sum_le_sum (s := J) (fun i hi => (compare i hi).1)
  have lower := sum_le_sum (s := J) (fun i hi => (compare i hi).2)
  rw [sum_add_distrib] at upper lower
  exact ⟨upper.trans (Nat.add_le_add_left total _), lower.trans (Nat.add_le_add_left total _)⟩

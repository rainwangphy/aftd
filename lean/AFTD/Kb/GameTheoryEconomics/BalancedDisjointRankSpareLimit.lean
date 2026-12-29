import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleTwoRanksObstruction

/-!
# balanced_disjoint_rank_spare_limit

Topic: fair_division   Node: 1f733d55fe75

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiment 91388. Small-rank disjoint families need at least n−1 spares to guarantee even a packing avoiding the second family. The numerical obstruction is the star construction for the two-color matching Ramsey lower bound.

Let k be positive and s+1 < n. On kn+s items there are two families of k-sets, the first empty, such that any n disjoint k-sets include one inside the second family and one outside it.
-/

open Finset

theorem balanced_disjoint_rank_spare_limit (n k s : ℕ) (kpos : 0 < k) (small : s+1 < n) :
    ∃ H L : Finset (Fin (k*n+s)) → Prop, (∀ Y, ¬ H Y) ∧
      (∀ F : Fin n → Finset (Fin (k*n+s)), (∀ i, (F i).card = k) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
        (∃ i, ¬ L (F i)) ∧ (∃ i, L (F i))) := by
  classical
  have big : 1 ≤ n*k := Nat.succ_le_of_lt (Nat.mul_pos (by omega) kpos)
  obtain ⟨B,_,cb⟩ := exists_subset_card_eq (show s+1 ≤ (univ : Finset (Fin (k*n+s))).card by
    rw [card_univ,Fintype.card_fin,Nat.mul_comm k]; omega)
  let L := fun Y : Finset (Fin (k*n+s)) => 1 ≤ (Y ∩ B).card
  refine ⟨fun _ => False,L,fun _ => id,?_⟩
  intro F card sep
  constructor
  · by_contra! all
    have le := RankBarrier3369.count (c := 1) sep B all
    omega
  · by_contra! none
    have le := RankBarrier3369.count (c := k) sep Bᶜ (by
      intro i
      apply le_trans (card i).ge
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨hx,mem_compl.mpr fun h =>
        none i (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,h⟩⟩)⟩)
    rw [card_compl,Fintype.card_fin,Nat.mul_comm n k] at le
    rw [Nat.mul_comm n k] at big
    omega

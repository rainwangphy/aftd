import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainAffineCover

/-!
# balanced_chain_robust_cut

Topic: combinatorics   Node: b8133bb14bb6

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

On 2(p+t) labels with p prime, suppose every (p+t)-set Y belongs to the service family of some index i and meets its set A i in exactly k i labels, with t < k i < p. After specifying any t members of Y, at least p indices still have a service set containing them.
-/

open Finset in

theorem balanced_chain_robust_cut {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p t : ℕ} [Fact p.Prime] (U : Finset α) (hU : U.card = 2*(p+t))
    (I : Finset ι) (A : ι → Finset α) (k : ι → ℕ) (R : ι → Finset (Finset α))
    (hk : ∀ i ∈ I, t < k i ∧ k i < p)
    (serve : ∀ Y ⊆ U, Y.card = p+t → ∃ i ∈ I, Y ∈ R i ∧ (Y ∩ A i).card = k i)
    (B : Finset α) (hB : B ⊆ U) (hb : B.card = t) :
    p ≤ (I.filter (fun i => ∃ Y ∈ R i, B ⊆ Y)).card := by
  obtain ⟨V, hv, hv'⟩ := exists_subset_card_eq
    (show 2*p ≤ (U \ B).card by rw [card_sdiff_of_subset hB, hU, hb]; omega)
  let a (i : ι) (x : α) : ZMod p := if x ∈ A i then 1 else 0
  let b (i : ι) : ZMod p := ((k i - (B ∩ A i).card : ℕ) : ZMod p)
  refine balanced_chain_affine_cover V hv' _ a b ?_ ?_
  · intro i hi
    obtain ⟨hlo,hhi⟩ := hk i (mem_filter.mp hi).1
    have hsize : (B ∩ A i).card ≤ t := (card_le_card inter_subset_left).trans_eq hb
    have he : k i - (B ∩ A i).card < p := by omega
    intro h0
    have hz := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact (Nat.not_dvd_of_pos_of_lt (by omega) he) hz
  · intro Y hy hY
    have le := hy.trans hv
    have dis : Disjoint Y B := disjoint_left.mpr (fun x hx => (mem_sdiff.mp (le hx)).2)
    have hsub : Y ∪ B ⊆ U :=
      union_subset (fun x hx => (mem_sdiff.mp (le hx)).1) hB
    obtain ⟨i, hi, hr, hei⟩ := serve _ hsub (by rw [card_union_of_disjoint dis, hY, hb])
    refine ⟨i, mem_filter.mpr ⟨hi, _, hr, subset_union_right⟩, ?_⟩
    rw [union_inter_distrib_right, card_union_of_disjoint
      (dis.mono inter_subset_left inter_subset_left)] at hei
    have hdiff : k i - (B ∩ A i).card = (Y ∩ A i).card := by omega
    have seteq : Y.filter (· ∈ A i) = Y ∩ A i := by ext; simp
    simp only [a, b, sum_boole, seteq, hdiff]

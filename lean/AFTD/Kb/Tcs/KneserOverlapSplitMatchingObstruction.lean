import AFTD.Prelude

/-!
# kneser_overlap_split_matching_obstruction

Topic: combinatorics   Node: 0ffd9eb641b7

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Projecting the single-prefix matching bound to the original two-color problem. Experiments 94650 and 94651 on independent layer matchings.

Let K be the 5-subsets of the first 11 natural numbers, H the 5-subsets of the first six, and Z the 4-subsets of the first 11 disjoint from some member of H. Each pair in H has intersection size at least two, each pair in Z meets, and K outside H has size 456. This is strictly smaller than the sum of binomial(2a+1,a−i) times binomial(2(5−a)+1,5−a+i) for natural i<min(2,a+1), for every natural a<5.
-/

open Finset in
theorem kneser_overlap_split_matching_obstruction :
    let K := (range 11).powersetCard 5
    let H := (range 6).powersetCard 5
    let Z := ((range 11).powersetCard 4).filter fun T => ∃ P ∈ H, Disjoint T P
    (∀ P ∈ H, ∀ Q ∈ H, 2 ≤ (P ∩ Q).card) ∧
    (∀ T ∈ Z, ∀ U ∈ Z, ¬Disjoint T U) ∧
    (K \ H).card = 456 ∧
    ∀ a < 5, (K \ H).card < ∑ i ∈ range (min 2 (a+1)),
      (2*a+1).choose (a-i) * (2*(5-a)+2-1).choose (5-a+i) := by
  intro K H Z
  have sub : H ⊆ K := by
    intro P h
    obtain ⟨u,v⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨u.trans (range_mono (by decide)),v⟩
  have count : (K \ H).card = 456 := by
    rw [card_sdiff_of_subset sub]
    unfold K H
    rw [card_powersetCard,card_powersetCard,card_range,card_range]
    decide +kernel
  have tail (T) (h : T ∈ Z) :
      T \ range 6 ⊆ range 11 \ range 6 ∧ 3 ≤ (T \ range 6).card := by
    obtain ⟨t,P,hp,d⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_powersetCard.mp t
    obtain ⟨a,b⟩ := mem_powersetCard.mp hp
    have le := card_le_card (union_subset
      (show T ∩ range 6 ⊆ range 6 from inter_subset_right) a)
    rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left d),card_range] at le
    have := card_sdiff_add_card_inter T (range 6)
    exact ⟨sdiff_subset_sdiff u Subset.rfl,by omega⟩
  refine ⟨?_,?_,count,?_⟩
  · intro P p Q q
    obtain ⟨u,v⟩ := mem_powersetCard.mp p
    obtain ⟨a,b⟩ := mem_powersetCard.mp q
    have le := card_le_card (union_subset u a)
    rw [card_range] at le
    have := card_union_add_card_inter P Q
    omega
  · intro T h U g d
    obtain ⟨u,v⟩ := tail T h
    obtain ⟨a,b⟩ := tail U g
    have le := card_le_card (union_subset u a)
    rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right sdiff_subset d)),card_sdiff_of_subset
      (range_mono (by decide : 6 ≤ 11)),card_range,card_range] at le
    omega
  · intro a ha
    rw [count]
    interval_cases a <;> decide +kernel

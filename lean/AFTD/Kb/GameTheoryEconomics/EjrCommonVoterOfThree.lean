import AFTD.Prelude

/-!
# ejr_common_voter_of_three

Topic: social_choice   Node: 3910bc9c47b7

Provenance: helper lemma. OP-22, arXiv:2007.01795, Q2. Crossing large cohesive groups on the nested core route after ejr_ranking_window. See the campaign blueprint for the four-size application.

Three groups of at least two thirds of an electorate, one strictly larger, have a common voter.
-/

open Finset

theorem ejr_common_voter_of_three {n : ℕ} (F G H : Finset (Fin n))
    (hF : 2*n ≤ 3*F.card) (hG : 2*n ≤ 3*G.card) (hH : 2*n < 3*H.card) :
    ∃ i ∈ F, i ∈ G ∧ i ∈ H := by
  have b (B : Finset (Fin n)) : B.card ≤ n := by
    simpa using card_le_card (subset_univ B)
  have u := b (F ∪ G)
  have v := b ((F ∩ G) ∪ H)
  have e := card_union_add_card_inter F G
  have f := card_union_add_card_inter (F ∩ G) H
  have pos : 0 < ((F ∩ G) ∩ H).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨hi,hH⟩ := mem_inter.mp hi
  exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2,hH⟩

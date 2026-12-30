import AFTD.Prelude

/-!
# finite_assignment_two_supported_columns

Topic: fair_division   Node: 9abdcde328e3

Provenance: helper lemma. OP-7, conditions for a minimal counterexample. Compare the earlier two-good permutation argument for a universal bottom pair and https://hexagonmath.org/2612.11073v1 for the four-good universal boundary. The four-agent free observer guarantee is reported in https://github.com/Nara3544/efx-four-agents-ten-goods/tree/23d62ec14b24c944cd5ac5bab038f9ee4cdbd84b/bottom-layer .

Let rows and columns have the same finite index type and let R specify acceptable columns. In one permutation, each row accepts its assigned column or one of two special columns. If each special column can be left unused by matching all but one row acceptably to the other columns, then there is a perfect acceptable matching.
-/

open Finset

theorem finite_assignment_two_supported_columns {α : Type*} [Fintype α]
    (R : α → α → Prop) (c t : α) (o p q : Equiv.Perm α)
    (ho : ∀ i, R i (o i) ∨ R i c ∨ R i t)
    (hp : ∀ i, p i ≠ c → R i (p i))
    (hq : ∀ i, q i ≠ t → R i (q i)) :
    ∃ r : Equiv.Perm α, ∀ i, R i (r i) := by
  classical
  let G (i : α) := univ.filter (R i)
  have hall (S : Finset α) : S.card ≤ (S.biUnion G).card := by
    let T := S.biUnion G
    have mem (i) (hi : i ∈ S) (j) (h : R i j) : j ∈ T :=
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have count (a : Equiv.Perm α) (ha : ∀ i ∈ S, a i ∈ T) : S.card ≤ T.card := by
      rw [← card_image_of_injective S a.injective]
      exact card_le_card (image_subset_iff.mpr ha)
    by_cases hc : c ∈ T
    · apply count p
      intro i hi
      by_cases h : p i = c
      · rwa [h]
      exact mem i hi _ (hp _ h)
    by_cases ht : t ∈ T
    · apply count q
      intro i hi
      by_cases h : q i = t
      · rwa [h]
      exact mem i hi _ (hq _ h)
    apply count o
    intro i hi
    rcases ho i with h|h|h
    · exact mem i hi _ h
    · exact (hc (mem i hi _ h)).elim
    exact (ht (mem i hi _ h)).elim
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => (mem_filter.mp (h i)).2⟩

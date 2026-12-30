import AFTD.Prelude

/-!
# finite_assignment_closed_vacancy

Topic: fair_division   Node: 8362407c2ec3

Provenance: helper lemma. OP-7, first conditions stage. Assignment interpretation of partial EFX with floors. Compare arXiv:2612.45371, Theorem 9 and the jointly vacant pair threshold of Definition 5.

On a finite square bipartite relation every diagonal except possibly e is available. A perfect matching exists if every set of labels containing e and closed under acceptable non-e columns contains a row accepting e.
-/

open Finset

theorem finite_assignment_closed_vacancy {α : Type*} [Fintype α]
    (R : α → α → Prop) (e : α) (hd : ∀ i, i ≠ e → R i i)
    (hs : ∀ S : Finset α, e ∈ S → (∀ i ∈ S, ∀ j, j ≠ e → R i j → j ∈ S) →
      ∃ i ∈ S, R i e) :
    ∃ p : Equiv.Perm α, ∀ i, R i (p i) := by
  classical
  let G (i : α) := univ.filter (R i)
  have hall (S : Finset α) : S.card ≤ (S.biUnion G).card := by
    let T := S.biUnion G
    have mem (i) (hi : i ∈ S) (j) (h : R i j) : j ∈ T :=
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have sub : S.erase e ⊆ T := by
      intro i hi
      obtain ⟨ne,h⟩ := mem_erase.mp hi
      exact mem i h i (hd i ne)
    by_contra! lt
    have he : e ∈ S := by
      by_contra h
      rw [erase_eq_of_notMem h] at sub
      exact (not_lt_of_ge (card_le_card sub)) lt
    have eq : S.erase e = T := eq_of_subset_of_card_le sub (by
      change T.card < S.card at lt
      rw [card_erase_of_mem he]; omega)
    have closed (i) (hi : i ∈ S) (j) (_ : j ≠ e) (h : R i j) : j ∈ S :=
      erase_subset _ _ (eq.symm ▸ mem i hi j h : j ∈ S.erase e)
    obtain ⟨i,hi,hie⟩ := hs S he closed
    exact (notMem_erase _ _) (eq.symm ▸ mem i hi e hie : e ∈ S.erase e)
  obtain ⟨p,hp,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp hall
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),fun i => (mem_filter.mp (h i)).2⟩

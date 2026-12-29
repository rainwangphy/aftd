import AFTD.Prelude

/-!
# balanced_pair_tail_obstruction

Topic: fair_division   Node: 2ec02f69cdb3

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiment 91288, with second high set trimmed to a singleton. Limitation of balanced_pair_tail_matching.

For three rows on six points one can choose a four-point pool and, in each row, a high set meeting that pool at most once and a disjoint forbidden set of size three. The maximum matching into the high sets has size two, attained by the first two rows. Yet no assignment of distinct nonforbidden points leaves at most one unused high choice in each row getting a high choice.
-/

open Finset
set_option maxHeartbeats 800000

theorem balanced_pair_tail_obstruction :
    ∃ (Z : Finset (Fin 6)) (D L : Fin 3 → Finset (Fin 6)), Z.card = 4 ∧
      (∀ i, (D i ∩ Z).card ≤ 1 ∧ (L i).card = 3 ∧ Disjoint (D i) (L i)) ∧
      (∀ B : Finset (Fin 3), ∀ g : ↥B → Fin 6, Function.Injective g →
        (∀ i : ↥B, g i ∈ D i) → B.card ≤ 2) ∧
      D 0 ≠ ∅ ∧ (∃ x ∈ D 0, ∃ y ∈ D 1, x ≠ y) ∧
      ¬ ∃ f : Fin 3 → Fin 6, Function.Injective f ∧ (∀ i, f i ∉ L i) ∧
        ∀ i, f i ∈ D i → ∀ x ∈ D i, ∀ y ∈ D i,
          (∀ j, f j ≠ x) → (∀ j, f j ≠ y) → x = y := by
  let D : Fin 3 → Finset (Fin 6) := ![{0,1,2},{3},∅]
  let L : Fin 3 → Finset (Fin 6) := ![{3,4,5},{0,1,2},{0,1,2}]
  refine ⟨{2,3,4,5},D,L,by decide,by decide,?_,by decide,by decide,?_⟩
  · intro B g _ h
    have sub : B ⊆ univ.erase 2 := by
      intro x hx
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      intro eq
      subst x
      have hm := h ⟨2,hx⟩
      change g ⟨2,hx⟩ ∈ (∅ : Finset (Fin 6)) at hm
      exact notMem_empty _ hm
    exact (card_le_card sub).trans (by decide)
  · rintro ⟨f,_,ok,guard⟩
    have inside : f 0 ∈ D 0 :=
      (show ∀ x, x ∉ L 0 → x ∈ D 0 by decide) _ (ok 0)
    obtain ⟨x,hx,y,hy,nx,ny,ne⟩ :=
      (show ∀ z : Fin 6, ∃ x ∈ D 0, ∃ y ∈ D 0, z ≠ x ∧ z ≠ y ∧ x ≠ y by decide) (f 0)
    have free (a) (ha : a ∈ D 0) (h : f 0 ≠ a) (j : Fin 3) : f j ≠ a := by
      by_cases e : j = 0
      · exact e.symm ▸ h
      have he := (show ∀ i, i ≠ 0 → L i = D 0 by decide) j e
      intro eq
      exact ok j (by rw [he,eq]; exact ha)
    exact ne (guard 0 inside x hx y hy (free _ hx nx) (free _ hy ny))

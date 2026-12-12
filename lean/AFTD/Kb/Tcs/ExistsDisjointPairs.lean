import AFTD.Prelude

/-!
# exists_disjoint_pairs

Topic: combinatorics   Node: 59b2e479e3c4

Provenance: helper lemma. arXiv:2612.16887 Section 1, paragraph 1

Every finite set X contains ⌊|X| / 2⌋ pairwise disjoint subsets of size 2.
-/

/-- Every finite set X contains ⌊|X|/2⌋ pairwise disjoint two-element subsets. -/
theorem exists_disjoint_pairs {α : Type*} [DecidableEq α] (X : Finset α) :
    ∃ P : Fin (X.card / 2) → Finset α,
      (∀ i, P i ⊆ X) ∧
      (∀ i, (P i).card = 2) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  let f : Fin X.card → α := fun k => ((Finset.equivFin X).symm k).1
  have hf_mem : ∀ k, f k ∈ X := fun k => ((Finset.equivFin X).symm k).2
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (Finset.equivFin X).symm.injective
  let P : Fin (X.card / 2) → Finset α := fun i =>
    {f ⟨2 * i.1, by omega⟩, f ⟨2 * i.1 + 1, by omega⟩}
  use P
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    dsimp [P] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hf_mem _
    · exact hf_mem _
  · intro i
    dsimp [P]
    apply Finset.card_pair
    intro h
    have := hf_inj h
    apply_fun Fin.val at this
    dsimp at this
    omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    dsimp [P] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · have := hf_inj h; apply_fun Fin.val at this; dsimp at this; omega
    · have := hf_inj h; apply_fun Fin.val at this; dsimp at this; omega
    · have := hf_inj h.symm; apply_fun Fin.val at this; dsimp at this; omega
    · have := hf_inj h; apply_fun Fin.val at this; dsimp at this; omega

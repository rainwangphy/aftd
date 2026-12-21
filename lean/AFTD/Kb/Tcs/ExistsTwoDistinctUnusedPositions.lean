import AFTD.Prelude

/-!
# exists_two_distinct_unused_positions

Topic: combinatorics   Node: 4dfc02c80e74

Provenance: helper lemma. folklore

Let α be a type, let I be a finite subset of α, let j be a natural number, and let p : Fin j → α be a map. If j + 2 ≤ I.card, then there exist elements s, t ∈ I such that s ≠ t, s ∉ Set.range p, and t ∉ Set.range p.
-/

/-- A finite set of cardinality at least j + 2 contains two distinct elements outside the range of any map from Fin j. -/
theorem exists_two_distinct_unused_positions {α : Type*}
    (I : Finset α) (j : ℕ) (p : Fin j → α) (hI : j + 2 ≤ I.card) :
    ∃ s t : α, s ∈ I ∧ t ∈ I ∧ s ≠ t ∧ s ∉ Set.range p ∧ t ∉ Set.range p := by
  classical
  let R : Finset α := (Finset.univ : Finset (Fin j)).image p
  have hR : R.card ≤ j := by
    dsimp [R]
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin j))) (f := p))
  have hle : I.card - R.card ≤ (I \ R).card := Finset.le_card_sdiff R I
  have hle' : I.card - j ≤ I.card - R.card := Nat.sub_le_sub_left hR I.card
  have hcard : 2 ≤ (I \ R).card := by omega
  have h1 : 1 < (I \ R).card := by omega
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp h1
  simp only [Finset.mem_sdiff] at hs ht
  refine ⟨s, t, hs.1, ht.1, hst, ?_, ?_⟩
  · intro hsr
    rcases hsr with ⟨k, rfl⟩
    exact hs.2 (by simp [R])
  · intro htr
    rcases htr with ⟨k, rfl⟩
    exact ht.2 (by simp [R])

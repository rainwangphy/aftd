import AFTD.Prelude

/-!
# split_sides_two_weakly_compatible_witness_card

Topic: combinatorics   Node: 6f4b7f2f1670

Provenance: helper lemma. step towards two_weakly_compatible_split_system_quadratic_bound

A witness side B appearing in a forbidden pattern of a 2-weakly compatible family is never small or huge: it has between 3 and n-3 elements, where n is the number of labels. Concretely, if p ≠ q, A has 4 elements with p, q not in A, a ∈ A, B has p and q on the same side, and exactly a from A on that side, then 3 ≤ |B| ≤ n-3.
-/

/-- A side witnessing a forbidden pattern has cardinality between 3 and n-3. -/
theorem split_sides_two_weakly_compatible_witness_card {n : ℕ} {p q a : Fin n} {A B : Finset (Fin n)}
    (hpq : p ≠ q) (hA : A.card = 4) (hpA : p ∉ A) (hqA : q ∉ A) (ha : a ∈ A)
    (hsame : p ∈ B ↔ q ∈ B) (htr : ∀ b ∈ A, ((b ∈ B ↔ p ∈ B) ↔ b = a)) :
    3 ≤ B.card ∧ B.card ≤ n - 3 := by
  have e : p ≠ a := by rintro rfl; contradiction
  have f : q ≠ a := by rintro rfl; contradiction
  have g : ({p,q,a} : Finset (Fin n)).card = 3 := by simp [hpq,e,f]
  have k : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha,hA]
  have z : (Finset.univ \ B).card = n - B.card := by
    simp [Finset.card_sdiff_of_subset]
  have t := (htr a ha).mpr rfl
  suffices h : 3 ≤ B.card ∧ 3 ≤ (Finset.univ \ B).card by omega
  by_cases hp : p ∈ B
  · have sub : ({p,q,a} : Finset (Fin n)) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hp
      · exact hsame.mp hp
      · exact t.mpr hp
    have rest : A.erase a ⊆ Finset.univ \ B := by
      intro x hx
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        hne ((htr x hm).mp (iff_of_true h hp))⟩
    exact ⟨g ▸ Finset.card_le_card sub,k ▸ Finset.card_le_card rest⟩
  · have sub : ({p,q,a} : Finset (Fin n)) ⊆ Finset.univ \ B := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hp
      · exact mt hsame.mpr hp
      · exact mt t.mp hp
    have rest : A.erase a ⊆ B := by
      intro x hx
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      by_contra h
      exact hne ((htr x hm).mp (iff_of_false h hp))
    exact ⟨k ▸ Finset.card_le_card rest,g ▸ Finset.card_le_card sub⟩

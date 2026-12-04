import AFTD.Prelude

/-!
# subtraction_condition_I_iff_add_subset

Topic: combinatorial_games   Node: ecacac6fbec6

Provenance: helper lemma. arXiv:2612.03458 Theorem 2.2

Let n be a natural number, S ⊆ (Fin n → ℕ), and let A and B be complementary subsets of Fin n → ℕ (that is, IsCompl A B). Then every move from a position in A lands in B (that is, ∀ a ∈ A, ∀ y, (∃ s ∈ S, a = y + s) → y ∈ B) if and only if A + S ⊆ B.
-/

open scoped Pointwise in
/-- Condition (I) of Theorem 2.1 is equivalent to A + S ⊆ B. -/
theorem subtraction_condition_I_iff_add_subset {n : ℕ}
    (S : Set (Fin n → ℕ)) (A B : Set (Fin n → ℕ)) (hAB : IsCompl A B) :
    (∀ a ∈ A, ∀ y, (∃ s ∈ S, a = y + s) → y ∈ B) ↔ A + S ⊆ B := by
  constructor
  · intro h x hx
    rw [Set.mem_add] at hx
    rcases hx with ⟨a, ha, s, hs, rfl⟩
    have hcover : A ∪ B = Set.univ := by simpa using hAB.sup_eq_top
    have hxunion : a + s ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rw [Set.mem_union] at hxunion
    rcases hxunion with hxA | hxB
    · exfalso
      have hb : a ∈ B := h (a + s) hxA a ⟨s, hs, rfl⟩
      exact Set.disjoint_left.mp hAB.disjoint ha hb
    · exact hxB
  · intro h a ha y hy
    rcases hy with ⟨s, hs, rfl⟩
    have hcover : A ∪ B = Set.univ := by simpa using hAB.sup_eq_top
    have hyunion : y ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rw [Set.mem_union] at hyunion
    rcases hyunion with hyA | hyB
    · exfalso
      have hb : y + s ∈ B := h (Set.add_mem_add hyA hs)
      exact Set.disjoint_left.mp hAB.disjoint ha hb
    · exact hyB

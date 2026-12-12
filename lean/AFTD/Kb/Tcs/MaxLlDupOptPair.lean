import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupOpt
import AFTD.Kb.Tcs.MaxLlDupIsLetterDuplicated

/-!
# max_ll_dup_opt_pair

Topic: algorithms   Node: 10d7e54be754

Provenance: formalization of a published result. Source: arXiv:2611.35916 Example 2.5

The optimum value of Max-LL-DUP on the two-symbol string [a, a] is 1.
-/

/-- The optimum value of Max-LL-DUP on [a, a] is 1. -/
theorem max_ll_dup_opt_pair {α : Type*} [DecidableEq α] (a : α) : max_ll_dup_opt [a, a] = 1 := by
  unfold max_ll_dup_opt
  have hset : {n : ℕ | ∃ T, T.Sublist [a, a] ∧ MaxLlDupIsLetterDuplicated T ∧ n = T.toFinset.card} = {1, 0} := by
    ext n
    constructor
    · rintro ⟨T, hsub, hT, rfl⟩
      have hmem : ∀ x ∈ T, x = a := by
        intro x hx
        have h := hsub.mem hx
        simp at h
        exact h
      have hsub' : T.toFinset ⊆ {a} := by
        intro x hx
        rw [List.mem_toFinset] at hx
        simp [hmem x hx]
      have hcard : T.toFinset.card ≤ 1 := by
        calc T.toFinset.card ≤ ({a} : Finset α).card := Finset.card_le_card hsub'
          _ = 1 := Finset.card_singleton a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl
      · refine ⟨[a, a], List.Sublist.refl _, ?_, by simp⟩
        simpa using MaxLlDupIsLetterDuplicated.cons a 2 (le_refl 2) [] MaxLlDupIsLetterDuplicated.nil (by intro h t ht; cases ht)
      · exact ⟨[], List.nil_sublist _, MaxLlDupIsLetterDuplicated.nil, by simp⟩
  rw [hset]
  simp

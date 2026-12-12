import AFTD.Prelude
import AFTD.Kb.Tcs.MaxLlDupOpt
import AFTD.Kb.Tcs.MaxLlDupIsLetterDuplicated

/-!
# max_ll_dup_opt_count_le_one

Topic: algorithms   Node: e84b40e6c751

Provenance: formalization of a published result. Source: arXiv:2611.35916 Def. 2.1

If every symbol occurs at most once in a string S, then the optimum value of Max-LL-DUP on S is 0.
-/

/-- When every symbol occurs at most once, the optimum value of Max-LL-DUP is 0. -/
theorem max_ll_dup_opt_count_le_one {α : Type*} [DecidableEq α] (S : List α) (h : ∀ a, S.count a ≤ 1) : max_ll_dup_opt S = 0 := by
  unfold max_ll_dup_opt
  have hset : {n : ℕ | ∃ T, T.Sublist S ∧ MaxLlDupIsLetterDuplicated T ∧ n = T.toFinset.card} = {0} := by
    ext n
    constructor
    · rintro ⟨T, hsub, hT, rfl⟩
      have hTnil : T = [] := by
        cases hT with
        | nil => rfl
        | cons a k hk tail htail hlead =>
          exfalso
          have hle : (List.replicate k a ++ tail).count a ≤ S.count a := List.Sublist.count_le a hsub
          have hc : (List.replicate k a ++ tail).count a = k + tail.count a := by
            rw [List.count_append]; simp
          have hs := h a
          omega
      simp [hTnil]
    · intro hn
      simp only [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨[], List.nil_sublist S, MaxLlDupIsLetterDuplicated.nil, by simp⟩
  rw [hset, csSup_singleton]

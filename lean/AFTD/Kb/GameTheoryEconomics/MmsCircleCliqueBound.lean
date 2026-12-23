import AFTD.Prelude

/-!
# mms_circle_clique_bound

Topic: fair_division   Node: 5f6a0118e80e

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Place N positions on a circle. When 2r ≤ N, any set of starts with no two separated by at least r steps in each direction has at most r elements.
-/

theorem mms_circle_clique_bound {N r : ℕ} (hr : 2*r ≤ N)
    (S : Finset (Fin N))
    (hs : ∀ u ∈ S, ∀ v ∈ S, u.val + r ≤ v.val → v.val + r ≤ u.val + N → False) :
    S.card ≤ r := by
  by_cases h : S.Nonempty
  · let w := S.min' h
    have hw : w ∈ S := S.min'_mem h
    let f := fun i : Fin N =>
      if i.val < w.val + r then i.val - w.val else i.val + r - (w.val+N)
    have hf (i) (hi : i ∈ S) : w.val ≤ i.val ∧
        (i.val < w.val + r ∨ w.val+N < i.val+r) := by
      have hw' : w ≤ i := S.min'_le i hi
      refine ⟨hw',?_⟩
      by_cases hlt : i.val < w.val + r
      · exact Or.inl hlt
      · exact Or.inr (lt_of_not_ge (hs w hw i hi (by omega)))
    rw [← Finset.card_range r]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have := hf i hi
      apply Finset.mem_range.mpr
      dsimp [f]
      split <;> omega
    · intro i hi j hj e
      have := hf i hi
      have := hf j hj
      have h₁ : i.val + r > j.val ∨ j.val + r > i.val + N := by
        by_contra! e
        exact hs i hi j hj e.1 e.2
      have h₂ : j.val + r > i.val ∨ i.val + r > j.val + N := by
        by_contra! e
        exact hs j hj i hi e.1 e.2
      dsimp [f] at e
      apply Fin.ext
      split_ifs at e <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

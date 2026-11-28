import AFTD.Prelude

/-!
# matroid_threshold_pool_single_point_mask

Topic: algorithms   Node: 3124fdd6e813

Provenance: helper lemma. Two-batch deterministic independence queries for OP-1998, building on the valid single-basis removal in Section 3 of https://arxiv.org/abs/2611.23624.

For a finite list of query pools and a point x, there is a set W containing x such that no pool containing x has exactly one point outside W. The harmonic number of its size is at most one plus the sum of reciprocal sizes of the pools containing x. Every other point of W shares with x a pool lying entirely in W.
-/

theorem matroid_threshold_pool_single_point_mask {n m : ℕ} (P : Fin m → Finset (Fin n))
    (x : Fin n) :
    ∃ W : Finset (Fin n), x ∈ W ∧
      harmonic W.card ≤ 1 + ∑ i ∈ Finset.univ.filter (fun i => x ∈ P i), ((P i).card : ℚ)⁻¹ ∧
      (∀ i, x ∈ P i → (P i \ W).card ≠ 1) ∧
      ∀ y ∈ W, y = x ∨ ∃ i, x ∈ P i ∧ y ∈ P i ∧ P i ⊆ W := by
  classical
  let rows := Finset.univ.filter (fun i => x ∈ P i)
  let w (i : Fin m) := ((P i).card : ℚ)⁻¹
  let used (S : Finset (Fin n)) := rows.filter (fun i => P i ⊆ S)
  let linked (S : Finset (Fin n)) := ∀ y ∈ S, y = x ∨ ∃ i, x ∈ P i ∧ y ∈ P i ∧ P i ⊆ S
  let ok (S : Finset (Fin n)) := x ∈ S ∧ linked S ∧ harmonic S.card ≤ 1 + ∑ i ∈ used S, w i
  let candidates := Finset.univ.filter ok
  have initial : ok {x} := by
    refine ⟨by simp, fun y hy => Or.inl (Finset.mem_singleton.mp hy), ?_⟩
    have hn : 0 ≤ ∑ i ∈ used {x}, w i := Finset.sum_nonneg (fun i _ => by dsimp [w]; positivity)
    simpa [harmonic, w] using hn
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image candidates Finset.card
    (show candidates.Nonempty from ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, initial⟩⟩)
  obtain ⟨hx, hlink, hsum⟩ : ok W := (Finset.mem_filter.mp hW).2
  refine ⟨W, hx, hsum.trans (add_le_add (le_refl 1) ?_), ?_, hlink⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by dsimp [w]; positivity)
  · intro i hxi hone
    obtain ⟨y, he⟩ := Finset.card_eq_one.mp hone
    have hy : y ∈ P i \ W := he ▸ Finset.mem_singleton_self y
    obtain ⟨hyi, hyW⟩ := Finset.mem_sdiff.mp hy
    have hsub : P i ⊆ insert y W := by
      intro z hz
      by_cases h : z ∈ W
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hz,h⟩)))
    have hi : i ∉ used W := fun hi => hyW ((Finset.mem_filter.mp hi).2 hyi)
    have hh : insert i (used W) ⊆ used (insert y W) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxi⟩, hsub⟩
      · obtain ⟨hj', hjW⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj',hjW.trans (Finset.subset_insert ..)⟩
    have hsum' := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hh
      (fun j _ _ => by dsimp [w]; positivity)
    rw [Finset.sum_insert hi] at hsum'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hyW] at hcard
    have hinv : ((W.card + 1 : ℕ) : ℚ)⁻¹ ≤ w i := by
      apply inv_anti₀ (by exact_mod_cast Finset.card_pos.mpr ⟨x,hxi⟩)
      exact_mod_cast hcard
    have hOK : ok (insert y W) := by
      refine ⟨Finset.mem_insert_of_mem hx, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inr ⟨i,hxi,hyi,hsub⟩
        · rcases hlink z hz with h | ⟨j,hj,hzj,hjW⟩
          · exact Or.inl h
          · exact Or.inr ⟨j,hj,hzj,hjW.trans (Finset.subset_insert ..)⟩
      · rw [Finset.card_insert_of_notMem hyW, harmonic_succ]
        linarith
    have hc := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOK⟩)
    simp [Finset.card_insert_of_notMem hyW] at hc

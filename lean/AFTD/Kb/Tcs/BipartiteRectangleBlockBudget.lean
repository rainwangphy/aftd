import AFTD.Prelude

/-!
# bipartite_rectangle_block_budget

Topic: graphs   Node: 10e02ecde909

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 §4. Count split row pairs in the graph of diagonals. Inspired by the matching reduction for OP-3190, with integer charges for components in place of rational edge weights.

For equally large finite subsets L and R, delete T and label the vertices. Suppose any undeleted pair across L and R has the same label. Count labels b for which some pair across the two sides has exactly one endpoint both undeleted and labeled b. This count is at most the number of deletions in the union.
-/

theorem bipartite_rectangle_block_budget {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L R T : Finset α) (col : α → β) (eq : L.card = R.card)
    (h : ∀ u ∈ L, u ∉ T → ∀ v ∈ R, v ∉ T → col u = col v) :
    ((Finset.univ.filter fun b => ∃ u ∈ L, ∃ v ∈ R,
      ((u ∉ T ∧ col u = b) ∧ ¬ (v ∉ T ∧ col v = b)) ∨
      ((v ∉ T ∧ col v = b) ∧ ¬ (u ∉ T ∧ col u = b)))).card ≤
      ((L ∪ R) ∩ T).card := by
  let W := Finset.univ.filter fun b => ∃ u ∈ L, ∃ v ∈ R,
    ((u ∉ T ∧ col u = b) ∧ ¬ (v ∉ T ∧ col v = b)) ∨
    ((v ∉ T ∧ col v = b) ∧ ¬ (u ∉ T ∧ col u = b))
  change W.card ≤ ((L ∪ R) ∩ T).card
  by_cases left : ∃ u ∈ L, u ∉ T
  · obtain ⟨x, hx, hxt⟩ := left
    by_cases right : ∃ v ∈ R, v ∉ T
    · obtain ⟨y, hy, hyt⟩ := right
      have single : W ⊆ ({col x} : Finset β) := by
        intro b hb
        obtain ⟨u, hu, v, hv, hxor⟩ := (Finset.mem_filter.mp hb).2
        apply Finset.mem_singleton.mpr
        rcases hxor with ⟨⟨ut, ub⟩, _⟩ | ⟨⟨vt, vb⟩, _⟩
        · exact ub.symm.trans ((h u hu ut y hy hyt).trans (h x hx hxt y hy hyt).symm)
        · exact vb.symm.trans (h x hx hxt v hv vt).symm
      by_cases live : W.Nonempty
      · have deleted : ((L ∪ R) ∩ T).Nonempty := by
          obtain ⟨b, hb⟩ := live
          obtain ⟨u, hu, v, hv, hxor⟩ := (Finset.mem_filter.mp hb).2
          rcases hxor with ⟨⟨ut, ub⟩, bad⟩ | ⟨⟨vt, vb⟩, bad⟩
          · refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hv), ?_⟩⟩
            by_contra vt
            exact bad ⟨vt, (h u hu ut v hv vt).symm.trans ub⟩
          · refine ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hu), ?_⟩⟩
            by_contra ut
            exact bad ⟨ut, (h u hu ut v hv vt).trans vb⟩
        calc
          W.card ≤ ({col x} : Finset β).card := Finset.card_le_card single
          _ = 1 := Finset.card_singleton _
          _ ≤ ((L ∪ R) ∩ T).card := Finset.card_pos.mpr deleted
      · rw [Finset.not_nonempty_iff_eq_empty.mp live, Finset.card_empty]
        exact Nat.zero_le _
    · have sub : W ⊆ L.image col := by
        intro b hb
        obtain ⟨u, hu, v, hv, hxor⟩ := (Finset.mem_filter.mp hb).2
        rcases hxor with ⟨⟨_, ub⟩, _⟩ | ⟨⟨vt, _⟩, _⟩
        · exact Finset.mem_image.mpr ⟨u, hu, ub⟩
        · exact (right ⟨v, hv, vt⟩).elim
      have inside : R ⊆ (L ∪ R) ∩ T := by
        intro v hv
        refine Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hv), ?_⟩
        by_contra vt
        exact right ⟨v, hv, vt⟩
      calc
        W.card ≤ (L.image col).card := Finset.card_le_card sub
        _ ≤ L.card := Finset.card_image_le
        _ = R.card := eq
        _ ≤ ((L ∪ R) ∩ T).card := Finset.card_le_card inside
  · have sub : W ⊆ R.image col := by
      intro b hb
      obtain ⟨u, hu, v, hv, hxor⟩ := (Finset.mem_filter.mp hb).2
      rcases hxor with ⟨⟨ut, _⟩, _⟩ | ⟨⟨_, vb⟩, _⟩
      · exact (left ⟨u, hu, ut⟩).elim
      · exact Finset.mem_image.mpr ⟨v, hv, vb⟩
    have inside : L ⊆ (L ∪ R) ∩ T := by
      intro u hu
      refine Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hu), ?_⟩
      by_contra ut
      exact left ⟨u, hu, ut⟩
    calc
      W.card ≤ (R.image col).card := Finset.card_le_card sub
      _ ≤ R.card := Finset.card_image_le
      _ = L.card := eq.symm
      _ ≤ ((L ∪ R) ∩ T).card := Finset.card_le_card inside

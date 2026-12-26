import AFTD.Prelude

/-!
# ef1_marked_items_support_bound

Topic: fair_division   Node: 4f688ba1db87

Provenance: original. Related work: OP-4560. Counterexample to requiring all agents to receive nonempty bundles, motivated by experiments 79447 and 79554. With four agents and six items, three marked items force an empty slot.

For natural m and n, mark the items of a subset H of Fin m. All agents share the valuation 2 on bundles meeting H, 1 on the empty bundle and 0 on all other bundles. Suppose a complete assignment a of the m items to n agents is EF1, meaning every ordered comparison holds directly or after deleting one item from the union from both bundles wherever it occurs. The number of agents receiving at least one item, the cardinality of the image of a, is at most the maximum of the number of marked and the number of unmarked items.
-/

open Finset

theorem ef1_marked_items_support_bound {m n : ℕ} (H : Finset (Fin m)) (a : Fin m → Fin n)
    (h :
      let v : Finset (Fin m) → ℝ := fun X =>
        if (X ∩ H).Nonempty then 2 else if X = ∅ then 1 else 0
      let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      ∀ i j, v (A j) ≤ v (A i) ∨
        ∃ g ∈ A i ∪ A j, v ((A j).erase g) ≤ v ((A i).erase g)) :
    (Finset.univ.image a).card ≤ max H.card (m - H.card) := by
  let A (k : Fin n) := univ.filter (fun g => a g = k)
  let v (X : Finset (Fin m)) : ℝ :=
    if (X ∩ H).Nonempty then 2 else if X = ∅ then 1 else 0
  by_cases hm : univ.image a ⊆ H.image a
  · exact ((card_le_card hm).trans card_image_le).trans (le_max_left _ _)
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hm
  have hi0 : (A i).Nonempty := by
    obtain ⟨g,hg,he⟩ := mem_image.mp hi
    exact ⟨g,mem_filter.mpr ⟨hg,he⟩⟩
  have hsep (X : Finset (Fin m)) (hx : X ⊆ A i) : ¬ (X ∩ H).Nonempty := by
    rintro ⟨g,hg⟩
    obtain ⟨hg,hg'⟩ := mem_inter.mp hg
    exact hi' (mem_image.mpr ⟨g,hg',(mem_filter.mp (hx hg)).2⟩)
  have vi : v (A i) = 0 := by simp [v,hsep _ (Subset.refl _),hi0.ne_empty]
  have hsub : univ.image a ⊆ (univ \ H).image a := by
    intro j hj
    by_contra hnot
    have sub : A j ⊆ H := by
      intro z hz
      by_contra hn
      exact hnot (mem_image.mpr ⟨z,by simp [hn],(mem_filter.mp hz).2⟩)
    have lower (X : Finset (Fin m)) (hx : X ⊆ A j) : 1 ≤ v X := by
      by_cases hX : X = ∅
      · simp [v,hX]
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hX
      have he : (X ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨hz, sub (hx hz)⟩⟩
      norm_num [v,he]
    obtain ⟨z,hz,he⟩ := mem_image.mp hj
    have ha : z ∈ A j := mem_filter.mpr ⟨hz,he⟩
    have hp : (A j ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨ha,sub ha⟩⟩
    have vj : v (A j) = 2 := by simp [v,hp]
    have hjne : j ≠ i := by intro e; rw [e,vi] at vj; norm_num at vj
    have hij : v (A j) ≤ v (A i) ∨
        ∃ g ∈ A i ∪ A j, v ((A j).erase g) ≤ v ((A i).erase g) := h i j
    rcases hij with h'|⟨g,hg,h'⟩
    · norm_num [vi,vj] at h'
    rcases mem_union.mp hg with hg|hg
    · have hgj : g ∉ A j :=
        fun e => hjne ((mem_filter.mp e).2.symm.trans (mem_filter.mp hg).2)
      rw [erase_eq_of_notMem hgj,vj] at h'
      have hle : v ((A i).erase g) ≤ 1 := by
        unfold v
        rw [if_neg (hsep _ (erase_subset _ _))]
        split <;> norm_num
      exact (by norm_num : ¬(2:ℝ) ≤ 1) (h'.trans hle)
    have hgi : g ∉ A i :=
      fun e => hjne ((mem_filter.mp hg).2.symm.trans (mem_filter.mp e).2)
    rw [erase_eq_of_notMem hgi,vi] at h'
    exact (by norm_num : ¬(1:ℝ) ≤ 0) ((lower _ (erase_subset _ _)).trans h')
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hc
  exact hc.trans (le_max_right _ _)

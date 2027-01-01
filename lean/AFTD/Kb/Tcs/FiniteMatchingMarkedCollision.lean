import AFTD.Prelude

/-!
# finite_matching_marked_collision

Topic: combinatorics   Node: 4eea93ef02dd

Provenance: helper lemma. OP-7, IN-3744. Matching step for extending the two-helper split in efx_three_holder_slack to arbitrary agent counts.

For a matching of a finite set W of slots to all but one of a finite set T of helpers under relation R, suppose every helper marks an acceptable slot in W. There is such a matching where the omitted helper and the helper assigned her marked slot both mark that slot.
-/

open Finset

theorem finite_matching_marked_collision {α β : Type*} [DecidableEq α]
    (T : Finset α) (W : Finset β) (R : α → β → Prop) (d : α → β)
    (hd : ∀ i ∈ T, d i ∈ W ∧ R i (d i))
    (h : ∃ (p : α) (f : β → α), p ∈ T ∧ Set.InjOn f ↑W ∧
      W.image f = T.erase p ∧ ∀ j ∈ W, R (f j) j) :
    ∃ (p : α) (f : β → α), p ∈ T ∧ Set.InjOn f ↑W ∧
      W.image f = T.erase p ∧ (∀ j ∈ W, R (f j) j) ∧ d (f (d p)) = d p := by
  classical
  let S := W.powerset.filter fun M =>
    ∃ (p : α) (f : β → α), p ∈ T ∧ Set.InjOn f ↑W ∧
      W.image f = T.erase p ∧ (∀ j ∈ W, R (f j) j) ∧ ∀ j ∈ M, d (f j) = j
  have hn : S.Nonempty := by
    obtain ⟨p,f,hp,hf,hi,hr⟩ := h
    exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      p,f,hp,hf,hi,hr,by simp⟩⟩
  obtain ⟨M,hM,hmax⟩ := S.exists_max_image card hn
  obtain ⟨hsub,p,f,hp,hf,hi,hr,hm⟩ := mem_filter.mp hM
  have sub := mem_powerset.mp hsub
  refine ⟨p,f,hp,hf,hi,hr,?_⟩
  by_contra hne
  have hnot : d p ∉ M := fun hdp => hne (hm _ hdp)
  obtain ⟨hw,haccept⟩ := hd p hp
  have old (j) (hj : j ∈ W) : f j ≠ p ∧ f j ∈ T := by
    apply mem_erase.mp
    rw [← hi]
    exact mem_image_of_mem f hj
  let g : β → α := fun j => Equiv.swap p (f (d p)) (f j)
  have changeAt : g (d p) = p := Equiv.swap_apply_right _ _
  have same (j) (hj : j ∈ W) (hne' : j ≠ d p) : g j = f j :=
    Equiv.swap_apply_of_ne_of_ne (old j hj).1 (fun h' => hne' (hf hj hw h'))
  have hg : Set.InjOn g ↑W :=
    fun _ ha _ hb e => hf ha hb ((Equiv.swap p (f (d p))).injective e)
  have rangeg : W.image g = T.erase (f (d p)) := by
    apply eq_of_subset_of_card_le
    · intro i hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      apply mem_erase.mpr
      by_cases e : j = d p
      · rw [e,changeAt]
        exact ⟨(old _ hw).1.symm,hp⟩
      · rw [same j hj e]
        exact ⟨fun h' => e (hf hj hw h'),(old j hj).2⟩
    · rw [card_image_of_injOn hg,card_erase_of_mem (old _ hw).2]
      have hcard := congrArg card hi
      rw [card_image_of_injOn hf,card_erase_of_mem hp] at hcard
      exact hcard.ge
  have more : insert (d p) M ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw sub),
      f (d p),g,(old _ hw).2,hg,rangeg,?_,?_⟩
    · intro j hj
      by_cases e : j = d p
      · rw [e,changeAt]
        exact haccept
      · rw [same j hj e]
        exact hr j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · rw [changeAt]
      · rw [same j (sub hj') (fun e => hnot (e ▸ hj'))]
        exact hm j hj'
  have bad := hmax _ more
  rw [card_insert_of_notMem hnot] at bad
  exact (Nat.not_succ_le_self _) bad

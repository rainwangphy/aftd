import AFTD.Prelude

/-!
# balanced_chain_disjoint_balls

Topic: combinatorics   Node: c70a1df100d1

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

From a finite collection of subsets of G with sizes r+1, choose a subcollection of total size at most the size of G such that each original subset intersects a chosen one of at least its size.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_disjoint_balls {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (G : Finset α) (W : ι → Finset α) (r : ι → ℕ)
    (sub : ∀ i ∈ I, W i ⊆ G) (size : ∀ i ∈ I, (W i).card = r i + 1) :
    ∃ J ⊆ I, (∑ i ∈ J, (r i + 1)) ≤ G.card ∧
      ∀ i ∈ I, ∃ j ∈ J, r i ≤ r j ∧ ∃ x ∈ W i, x ∈ W j := by
  induction I using Finset.strongInductionOn generalizing G with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|e
    · exact ⟨∅,by simp,by simp,by simp [e]⟩
    obtain ⟨i,hi,top⟩ := exists_max_image I r e
    let A := I.filter (fun j => Disjoint (W j) (W i))
    have ai : i ∉ A := by
      intro h
      have z := disjoint_self.mp (mem_filter.mp h).2
      have emp : W i = ∅ := z
      have := size i hi
      simp [emp] at this
    have lt : A ⊂ I := ⟨filter_subset _ _,fun h => ai (h hi)⟩
    have inside (j) (hj : j ∈ A) : W j ⊆ G \ W i := by
      obtain ⟨h,d⟩ := mem_filter.mp hj
      exact fun x hx => mem_sdiff.mpr ⟨sub j h hx,disjoint_left.mp d hx⟩
    obtain ⟨K,hK,small,allK⟩ := ih A lt (G \ W i) inside
      (fun j hj => size j (lt.1 hj))
    refine ⟨insert i K,insert_subset_iff.mpr ⟨hi,hK.trans lt.1⟩,?_,?_⟩
    · rw [sum_insert (fun h => ai (hK h)),← size i hi]
      have := card_le_card (sub i hi)
      rw [card_sdiff_of_subset (sub i hi)] at small
      omega
    intro j hj
    by_cases h : j ∈ A
    · obtain ⟨k,hk,z⟩ := allK j h
      exact ⟨k,mem_insert_of_mem hk,z⟩
    have nd : ¬ Disjoint (W j) (W i) := fun x => h (mem_filter.mpr ⟨hj,x⟩)
    exact ⟨i,mem_insert_self _ _,top j hj,not_disjoint_iff.mp nd⟩

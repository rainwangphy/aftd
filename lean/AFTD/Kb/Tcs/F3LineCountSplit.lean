import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount

/-!
# f3_line_count_split

Topic: combinatorics   Node: 825709e5a0cc

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

Suppose A is a subset of S and every pair of points of A whose third point lies in S has that third point in A. The line count of S exceeds that of A by at most the number of unordered pairs in S outside A.
-/

theorem f3_line_count_split {n : ℕ} {S A : Finset (Fin n → ZMod 3)} (ha : A ⊆ S)
    (hc : ∀ x ∈ A, ∀ y ∈ A, -(x+y) ∈ S → -(x+y) ∈ A) :
    f3_line_count S ≤ f3_line_count A + (S \ A).card.choose 2 := by
  let lines := fun B : Finset (Fin n → ZMod 3) =>
    (B.powersetCard 3).filter (fun T => ∑ x ∈ T, x = 0)
  let complete := fun T : Finset (Fin n → ZMod 3) => insert (-(∑ x ∈ T, x)) T
  have hsub : lines A ⊆ lines S :=
    Finset.filter_subset_filter _ (Finset.powersetCard_mono ha)
  have hcover : lines S \ lines A ⊆ ((S \ A).powersetCard 2).image complete := by
    intro L hL
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hL3, hz⟩ := Finset.mem_filter.mp hs
    obtain ⟨hls, h3⟩ := Finset.mem_powersetCard.mp hL3
    have hpair (T : Finset (Fin n → ZMod 3)) (ht : T ⊆ L) (ht2 : T.card = 2) :
        insert (-(∑ x ∈ T, x)) T = L := by
      obtain ⟨a, ha', he⟩ := Finset.exists_eq_insert_iff.mpr
        (show T ⊆ L ∧ T.card + 1 = L.card from ⟨ht, by omega⟩)
      rw [← he, Finset.sum_insert ha'] at hz
      have h : a = -(∑ x ∈ T, x) := eq_neg_of_add_eq_zero_left hz
      rw [← h]
      exact he
    have hi : (L ∩ A).card < 2 := by
      by_contra! h
      obtain ⟨T, ht, ht2⟩ := Finset.exists_subset_card_eq h
      have htl : T ⊆ L := ht.trans Finset.inter_subset_left
      have hta : T ⊆ A := ht.trans Finset.inter_subset_right
      have he := hpair T htl ht2
      have ha' : -(∑ x ∈ T, x) ∈ S := by
        apply hls
        rw [← he]
        exact Finset.mem_insert_self _ _
      have ha'' : -(∑ x ∈ T, x) ∈ A := by
        obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp ht2
        rw [Finset.sum_pair hxy] at ha' ⊢
        exact hc x (hta (by simp)) y (hta (by simp)) ha'
      apply hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, h3⟩, hz⟩
      rw [← he]
      exact Finset.insert_subset ha'' hta
    have h2 : 2 ≤ (L \ A).card := by
      have := Finset.card_sdiff_add_card_inter L A
      omega
    obtain ⟨T, ht, ht2⟩ := Finset.exists_subset_card_eq h2
    have htl : T ⊆ L := fun _ hx => (Finset.mem_sdiff.mp (ht hx)).1
    refine Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨?_,ht2⟩, hpair T htl ht2⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hls (htl hx),(Finset.mem_sdiff.mp (ht hx)).2⟩
  have hbound := (Finset.card_le_card hcover).trans Finset.card_image_le
  rw [Finset.card_powersetCard] at hbound
  change (lines S).card ≤ (lines A).card + _
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

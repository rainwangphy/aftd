import AFTD.Prelude

/-!
# balanced_chain_difference_support

Topic: combinatorics   Node: 93a89b251688

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

The union of all differences B minus A of size at most L between nested members A and B of a finite family F has size at most L times the size of F.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_difference_support {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (L : ℕ) :
    ∃ W : Finset α, W.card ≤ F.card * L ∧
      ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → (B \ A).card ≤ L → B \ A ⊆ W := by
  classical
  induction hF : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases e : ∃ A ∈ F, ∃ B ∈ F, A ⊆ B ∧ (B \ A).card ≤ L ∧ A ≠ B
    · obtain ⟨A,ha,B,hb,sub,le,ne⟩ := e
      let D := B \ A
      let f := fun X : Finset α => X \ D
      let G := F.image f
      have lt : G.card < F.card := by
        apply lt_of_le_of_ne card_image_le
        rw [ne_eq,card_image_iff]
        intro hi
        apply ne
        apply hi ha hb
        ext x
        by_cases h : x ∈ A
        · simp [f,D,h,sub h]
        · simp [f,D,h]
      obtain ⟨W,cw,hw⟩ := ih G.card (by omega) G rfl
      refine ⟨D ∪ W,(card_union_le _ _).trans ?_,?_⟩
      · have ad := Nat.mul_le_mul_right L (show G.card + 1 ≤ F.card from lt)
        rw [add_mul,one_mul,add_comm,hF] at ad
        exact (Nat.add_le_add le cw).trans ad
      intro X hx Y hy hxy hsize
      have inc : f X ⊆ f Y := sdiff_subset_sdiff hxy (Subset.refl D)
      have part : f Y \ f X ⊆ Y \ X := by
        intro x h
        simp only [f,mem_sdiff] at h ⊢
        exact ⟨h.1.1,fun z => h.2 ⟨z,h.1.2⟩⟩
      have hh := hw _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) inc
        ((card_le_card part).trans hsize)
      intro x h
      by_cases dx : x ∈ D
      · exact mem_union_left _ dx
      apply mem_union_right
      apply hh
      obtain ⟨y,nx⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨y,dx⟩, fun z => nx (mem_sdiff.mp z).1⟩
    refine ⟨∅,by simp,?_⟩
    intro A ha B hb sub le
    have eq : A = B := Classical.byContradiction fun h => e ⟨A,ha,B,hb,sub,le,h⟩
    simp [eq]

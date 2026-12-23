import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_intersecting_extension

Topic: fair_division   Node: 498c610563f7

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A pairwise intersecting family of subsets of a nonempty class C extends to a monotone self-dual winning rule on C. Intersection is required also between a member and itself.
-/

theorem mms_intersecting_extension {α : Type} [DecidableEq α] {C : Finset α}
    (hc : C.Nonempty) (F : Finset α → Prop)
    (hs : ∀ S, F S → S ⊆ C)
    (hd : ∀ S T, F S → F T → ¬ Disjoint S T) :
    ∃ W : Finset α → Prop, mms_self_dual C W ∧ ∀ S, F S → W S := by
  classical
  obtain ⟨x,hx⟩ := hc
  let H := fun S : Finset α => ∃ T, F T ∧ T ⊆ S
  have hm {S T} (hst : S ⊆ T) (h : H S) : H T := by
    obtain ⟨A,ha,he⟩ := h
    exact ⟨A,ha,he.trans hst⟩
  have ne (S) (h : H S) : ¬ H (C \ S) := by
    rintro ⟨B,hb,hb'⟩
    obtain ⟨A,ha,ha'⟩ := h
    exact hd A B ha hb (Disjoint.mono ha' hb' Finset.disjoint_sdiff)
  let W := fun S : Finset α => H S ∨ (¬ H (C \ S) ∧ x ∈ S)
  refine ⟨W,⟨?_,?_⟩,fun S h => Or.inl ⟨S,h,Finset.Subset.refl _⟩⟩
  · intro S T hst hw
    rcases hw with h | ⟨h,e⟩
    · exact Or.inl (hm hst h)
    · exact Or.inr ⟨fun ht => h (hm
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl C) hst) ht),hst e⟩
  · intro S
    have hh : H (C \ (C \ S)) ↔ H S := by
      constructor
      · apply hm
        intro z hz
        obtain ⟨hc',hn⟩ := Finset.mem_sdiff.mp hz
        exact Classical.byContradiction fun he => hn (Finset.mem_sdiff.mpr ⟨hc',he⟩)
      · rintro ⟨A,ha,he⟩
        exact ⟨A,ha,fun _ h => Finset.mem_sdiff.mpr
          ⟨hs A ha h,fun hi => (Finset.mem_sdiff.mp hi).2 (he h)⟩⟩
    dsimp only [W]
    rw [hh,Finset.mem_sdiff]
    by_cases h : H S
    · simp [h, ne S h]
    · by_cases e : H (C \ S) <;> simp [h,e,hx]

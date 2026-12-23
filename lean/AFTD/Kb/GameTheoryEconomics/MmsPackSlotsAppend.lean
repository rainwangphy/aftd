import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_pack_slots_append

Topic: fair_division   Node: f9743b8a6626

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Packings on disjoint pools concatenate to a packing on their union.
-/

theorem mms_pack_slots_append {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop}
    {U M N : Finset α} {L K : List (ι × Bool)} (h : mms_pack_slots W U M L) (k : mms_pack_slots W U N K)
    (hd : Disjoint M N) : mms_pack_slots W U (M ∪ N) (L ++ K) := by
  induction L generalizing M with
  | nil => exact mms_pack_slots_mono k Finset.subset_union_right (Finset.Subset.refl _)
  | cons a L ih =>
    rcases a with ⟨i,b⟩
    obtain ⟨S,hs,hw,hu,ht⟩ := h
    refine ⟨S, hs.trans Finset.subset_union_left, hw, hu, ?_⟩
    apply mms_pack_slots_mono (ih ht (Disjoint.mono_left Finset.sdiff_subset hd)) _ (Finset.Subset.refl _)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hm, hn⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, fun e =>
      Finset.disjoint_left.mp hd (hs e) hx⟩

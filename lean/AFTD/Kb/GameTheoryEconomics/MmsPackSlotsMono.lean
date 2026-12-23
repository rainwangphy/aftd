import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_pack_slots_mono

Topic: fair_division   Node: 291b8bc1336d

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A packing remains valid when its pool expands and its forbidden set shrinks.
-/

theorem mms_pack_slots_mono {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop}
    {U V M N : Finset α} {L : List (ι × Bool)} (h : mms_pack_slots W U M L) (hm : M ⊆ N) (hu : V ⊆ U) :
    mms_pack_slots W V N L := by
  induction L generalizing M N with
  | nil => trivial
  | cons a L ih =>
    rcases a with ⟨i,b⟩
    obtain ⟨S,hs,hw,hd,ht⟩ := h
    exact ⟨S, hs.trans hm, hw, fun e => Disjoint.mono_right hu (hd e),
      ih ht (Finset.sdiff_subset_sdiff hm (Finset.Subset.refl S))⟩

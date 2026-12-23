import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_pack_slots_perm

Topic: fair_division   Node: 57feb2d1e4a7

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Reordering requests preserves feasibility of a packing.
-/

theorem mms_pack_slots_perm {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop}
    {U M : Finset α} {L K : List (ι × Bool)} (hp : List.Perm L K) (h : mms_pack_slots W U M L) :
    mms_pack_slots W U M K := by
  induction hp generalizing M with
  | nil => exact h
  | cons a _ ih =>
    rcases a with ⟨i,v⟩
    obtain ⟨S,hs,hw,hd,hl⟩ := h
    exact ⟨S,hs,hw,hd,ih hl⟩
  | swap a b l =>
    rcases a with ⟨i,v⟩
    rcases b with ⟨j,w⟩
    obtain ⟨X,hx,hv,hd,Y,hy,hw,he,hl⟩ := h
    refine ⟨Y,hy.trans Finset.sdiff_subset,hw,he,X,?_,hv,hd,?_⟩
    · exact fun _ hh => Finset.mem_sdiff.mpr ⟨hx hh, fun h' => (Finset.mem_sdiff.mp (hy h')).2 hh⟩
    · exact mms_pack_slots_mono hl (by intro x; simp only [Finset.mem_sdiff]; tauto) (Finset.Subset.refl _)
  | trans _ _ ih ih' => exact ih' (ih h)

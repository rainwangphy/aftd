import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsProtectedCut
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_replace_wins

Topic: fair_division   Node: e8f7bb0ff8aa

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Suppose a packing of L followed by a wins of type i is impossible, and a+b ≤ d+1. In any packing of L and K one can replace L by b wins of type i while keeping K feasible.
-/

theorem mms_replace_wins {α ι : Type} [DecidableEq α] [Fintype α] {d : ℕ}
    {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α}
    {L K : List (ι × Bool)} (h : mms_cut_blocks W C) (i : ι) (a b : ℕ) (hab : a + b ≤ d + 1)
    (fail : ¬ mms_pack_slots W ∅ Finset.univ (L ++ List.replicate a (i,false)))
    (stock : mms_pack_slots W ∅ Finset.univ (L ++ K)) :
    mms_pack_slots W ∅ Finset.univ (List.replicate b (i,false) ++ K) := by
  obtain ⟨X,Y,_,_,hxy,hx,hy,_⟩ := mms_pack_slots_split stock
  rcases mms_protected_cut h i X ∅ a 0 b 0 hab (by omega) with he | hr | ⟨hn,_⟩
  · exact (fail (mms_pack_slots_mono
      (mms_pack_slots_append hx he Finset.disjoint_sdiff)
      (Finset.subset_univ _) (Finset.Subset.refl _))).elim
  · exact mms_pack_slots_mono (mms_pack_slots_append (hr ∅ false (by simp)) hy hxy)
      (Finset.subset_univ _) (Finset.Subset.refl _)
  · omega

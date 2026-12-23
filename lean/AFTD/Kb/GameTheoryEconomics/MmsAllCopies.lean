import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsProtectedCut
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_all_copies

Topic: fair_division   Node: 96edb4001056

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Every type by itself can obtain d disjoint wins.
-/

theorem mms_all_copies {α ι : Type} [DecidableEq α] [Fintype α] {d : ℕ}
    {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α} (h : mms_cut_blocks W C) (i : ι) :
    mms_pack_slots W ∅ Finset.univ (List.replicate d (i,false)) := by
  rcases mms_protected_cut h i ∅ ∅ d 0 1 0 (by omega) (by omega) with he | hr | ⟨hn,_⟩
  · simpa using he
  · have z := hr ∅ false (by simp)
    obtain ⟨S,hs,hw,_⟩ := z
    have h0 : S = ∅ := Finset.Subset.antisymm hs (Finset.empty_subset _)
    subst S
    suffices ∀ j, mms_pack_slots W ∅ Finset.univ (List.replicate j (i,false)) from this _
    intro j
    induction j with
    | zero => trivial
    | succ j ih => exact ⟨∅,Finset.empty_subset _,hw,by simp,by simpa using ih⟩
  · omega

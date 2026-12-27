import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota

/-!
# mms_four_forces_two_labels

Topic: fair_division   Node: 23553dceb19c

Provenance: helper lemma. OP-4106, IN-2920. Step toward subadditive_half_mms_five. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/four_by_four.md and session2.md.

Five rows each partition a finite ground set into five classes. Each rejects the empty set, every win is contained in a class, wins within a class intersect and each split of a class has a winning side. Assume no two distinct rows can receive four disjoint wins each simultaneously. Whenever four disjoint wins of one row fit in a set, two different classes of any other row win on their intersections with that set.
-/

theorem mms_four_forces_two_labels {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (localWin : ∀ i S, W i S → ∃ j, S ⊆ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (no44 : ∀ i j : Fin 5, i ≠ j →
      ¬ mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,j,j].map fun x => (x,false)))
    (i j : Fin 5) (ij : i ≠ j) (S : Finset α)
    (p : mms_pack_slots W ∅ S ([i,i,i,i].map fun x => (x,false))) :
    ∃ x y, x ≠ y ∧ W j (C j x ∩ S) ∧ W j (C j y ∩ S) := by
  classical
  change MmsNext.P W S [i,i,i,i] at p
  let F := Finset.univ.filter fun k => W j (C j k ∩ S)
  have two : 1 < F.card := by
    by_contra! low
    have size : 4 ≤ (Finset.univ \ F).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      omega
    have more : MmsNext.P W (Finset.univ \ S) (List.replicate 4 j) := by
      apply MmsNext.reps.mpr
      apply MmsDouble.pick (fun k => C j k \ S) size
        (fun _ _ h => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset ((cut j).1 h))
      · exact fun k h => ((cut j).2 k S).resolve_left fun w =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)
      exact fun _ _ => Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    exact no44 i j ij ((p.join more Finset.disjoint_sdiff).up (Finset.subset_univ _))
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp two
  exact ⟨x,y,xy,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

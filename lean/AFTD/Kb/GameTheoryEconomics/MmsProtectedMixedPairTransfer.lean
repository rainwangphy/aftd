import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFourForcesTwoLabels
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota

/-!
# mms_protected_mixed_pair_transfer

Topic: fair_division   Node: 95f78e21fea4

Provenance: helper lemma. OP-4106, IN-2920. Step toward subadditive_half_mms_five. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/four_by_four.md and session2.md.

Five rows each partition a finite ground set into five classes. Each rejects the empty set, every win is contained in a class, wins within a class intersect and each split of a class has a winning side. Assume no two distinct rows can receive four disjoint wins each simultaneously. Assume there is no disjoint win for every row. A set S supports disjoint wins of two distinct rows. A disjoint win X of a third row exists, and their union avoids one complete class of a fourth row. Then S itself supports a win of the third row.
-/

theorem mms_protected_mixed_pair_transfer {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (localWin : ∀ i S, W i S → ∃ j, S ⊆ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (no44 : ∀ i j : Fin 5, i ≠ j →
      ¬ mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,j,j].map fun x => (x,false)))
    (a b c d e t : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (miss : ¬ mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)))
    (S X : Finset α) (safe : Disjoint (S ∪ X) (C e t)) (off : Disjoint S X)
    (p : mms_pack_slots W ∅ S [(a,false),(b,false)]) (q : W c X) :
    ∃ Y ⊆ S, W c Y := by
  classical
  change MmsNext.P W S [a,b] at p
  let T := S ∪ X
  have tri : MmsNext.P W T [a,b,c] := p.join (MmsNext.one q) off
  have no : ¬ MmsNext.P W (Finset.univ \ T) ([d] ++ [d]) := by
    intro z
    obtain ⟨A,B,sub,sep,w,v⟩ := z.pieces
    have free : C e t ⊆ Finset.univ \ T :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,safe.symm⟩
    have both : MmsNext.P W (Finset.univ \ T) [d,e] := by
      rcases (cut e).2 t A with u|u
      · exact (v.join (MmsNext.one u) (sep.symm.mono_right Finset.inter_subset_right)).up
          (Finset.union_subset (Finset.subset_union_right.trans sub)
            (Finset.inter_subset_left.trans free))
      exact (w.join (MmsNext.one u) Finset.disjoint_sdiff).up
        (Finset.union_subset (Finset.subset_union_left.trans sub)
          (Finset.sdiff_subset.trans free))
    exact miss (((tri.join both Finset.disjoint_sdiff).shuffle
      (MmsNext.pairwiseOrder ab ac ad ae bc bd be cd ce de)).up (Finset.subset_univ _))
  let F := Finset.univ.filter fun k => W d (C d k ∩ T)
  have size : 4 ≤ F.card := by
    by_contra! low
    have big : 2 ≤ (Finset.univ \ F).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      omega
    apply no
    apply (MmsNext.reps (n := 2) (a := d)).mpr
    apply MmsDouble.pick (fun k => C d k \ T) big
      (fun _ _ h => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset ((cut d).1 h))
    · exact fun k h => ((cut d).2 k T).resolve_left fun w =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)
    exact fun _ _ => Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  have four : MmsNext.P W T (List.replicate 4 d) := by
    apply MmsNext.reps.mpr
    exact MmsDouble.pick (fun k => C d k ∩ T) size
      (fun _ _ h => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ((cut d).1 h))
      (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ => Finset.inter_subset_right)
  obtain ⟨u,v,uv,wu,wv⟩ := mms_four_forces_two_labels cut ne cov localWin simple no44 d c cd.symm T four
  obtain ⟨k,hk⟩ := localWin c X q
  have sub (z : Fin 5) (hz : z ≠ k) : C c z ∩ T ⊆ S := by
    intro x hx
    obtain ⟨s,r⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp r).resolve_right fun h =>
      Finset.disjoint_left.mp ((cut c).1 hz) s (hk h)
  by_cases h : u = k
  · exact ⟨_,sub v (fun g => uv (h.trans g.symm)),wv⟩
  exact ⟨_,sub u h,wu⟩

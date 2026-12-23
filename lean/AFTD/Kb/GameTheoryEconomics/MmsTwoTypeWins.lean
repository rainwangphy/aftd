import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsReplaceWins
import AFTD.Kb.GameTheoryEconomics.MmsAllCopies
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono

/-!
# mms_two_type_wins

Topic: fair_division   Node: 5d4ee39f5538

Provenance: helper lemma. Cut-class form of the two-type step towards subadditive_half_mms_three_majority_types. Compare arXiv:2502.05141 Theorem 2 on subadditive valuations. This proof uses repeated replacements.

With d disjoint cut classes per type, any x wins of one type and y of another can be packed together when x+y=d.
-/

theorem mms_two_type_wins {α ι : Type} [DecidableEq α] [Fintype α] {x y d : ℕ}
    {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α}
    (h : mms_cut_blocks W C) (a b : ι) (hxy : x+y = d) :
    mms_pack_slots W ∅ Finset.univ (List.replicate x (a,false) ++ List.replicate y (b,false)) := by
  by_contra fail
  have fa : ¬ mms_pack_slots W ∅ Finset.univ
      (List.replicate y (b,false) ++ List.replicate x (a,false)) :=
    fun p => fail (mms_pack_slots_perm List.perm_append_comm p)
  have progress (t : ℕ) : ∃ u v : ℕ, u ≤ d ∧ v ≤ d ∧ d+t ≤ u+v ∧
      mms_pack_slots W ∅ Finset.univ
        (List.replicate u (a,false) ++ List.replicate v (b,false)) := by
    induction t with
    | zero => exact ⟨d,0,le_rfl,Nat.zero_le _,by omega,by simpa using mms_all_copies h a⟩
    | succ t ih =>
      obtain ⟨u,v,hu,hv,ht,hw⟩ := ih
      by_cases ha : x ≤ u
      · have p : mms_pack_slots W ∅ Finset.univ (List.replicate x (a,false) ++
            (List.replicate (u-x) (a,false) ++ List.replicate v (b,false))) := by
          rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le ha]
          exact hw
        have hlow : v < y := by
          by_contra! he
          rw [show v = y + (v-y) by omega, List.replicate_add] at p
          have q := mms_pack_slots_perm
            (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)) p
          rw [← List.append_assoc] at q
          obtain ⟨_,_,_,_,_,hh,_⟩ := mms_pack_slots_split q
          exact fail (mms_pack_slots_mono hh (Finset.subset_univ _) (Finset.Subset.refl _))
        have q := mms_replace_wins h b y (x+1) (by omega) fail p
        refine ⟨u-x,x+1+v,by omega,by omega,by omega,?_⟩
        rw [List.replicate_add (x+1)]
        exact mms_pack_slots_perm (List.perm_append_comm_assoc _ _ _) q
      · have p : mms_pack_slots W ∅ Finset.univ (List.replicate y (b,false) ++
            (List.replicate (v-y) (b,false) ++ List.replicate u (a,false))) := by
          rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le (by omega)]
          exact mms_pack_slots_perm List.perm_append_comm hw
        have q := mms_replace_wins h a x (y+1) (by omega) fa p
        refine ⟨y+1+u,v-y,by omega,by omega,by omega,?_⟩
        rw [List.replicate_add (y+1),List.append_assoc]
        exact mms_pack_slots_perm (List.Perm.append_left _ List.perm_append_comm) q
  obtain ⟨u,v,hu,hv,ht,_⟩ := progress (d+1)
  omega

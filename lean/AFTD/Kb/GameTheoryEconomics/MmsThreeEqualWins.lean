import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsReplaceWins
import AFTD.Kb.GameTheoryEconomics.MmsAllCopies
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono

/-!
# mms_three_equal_wins

Topic: fair_division   Node: 44fee3cf1143

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For any three types with 3k disjoint cut classes each, k wins of each type can be packed together.
-/

theorem mms_three_equal_wins {α ι : Type} [DecidableEq α] [Fintype α] {W : ι → Finset α → Prop} {k : ℕ} {C : ι → Fin (3*k) → Finset α} (h : mms_cut_blocks W C)
    (a b c : ι) :
    mms_pack_slots W ∅ Finset.univ (List.replicate k (a,false) ++
      List.replicate k (b,false) ++ List.replicate k (c,false)) := by
  classical
  let A := List.replicate k (a,false)
  let B := List.replicate k (b,false)
  let D := List.replicate k (c,false)
  let win := mms_pack_slots W ∅ Finset.univ
  have start : win (A ++ A ++ B) := by
    by_contra bad
    have fail : ¬ win (B ++ List.replicate (2*k) (a,false)) := by
      rw [two_mul,List.replicate_add]
      exact fun p => bad (mms_pack_slots_perm List.perm_append_comm p)
    have z : win (B ++ (B ++ B)) := by
      have z := mms_all_copies h b
      rw [show 3*k=k+(k+k) by omega,List.replicate_add,List.replicate_add] at z
      exact z
    have z1 := mms_replace_wins h a (2*k) k (by omega) fail z
    have z2 : win (B ++ (A ++ B)) :=
      mms_pack_slots_perm (List.perm_append_comm_assoc _ _ _) z1
    exact bad (by simpa only [A,List.append_assoc] using
      mms_replace_wins h a (2*k) k (by omega) fail z2)
  by_contra bad
  have fC : ¬ win ((A ++ B) ++ List.replicate k (c,false)) := bad
  have fB : ¬ win ((A ++ D) ++ List.replicate k (b,false)) :=
    fun p => bad (mms_pack_slots_perm (by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm) p)
  have fA : ¬ win ((B ++ D) ++ List.replicate k (a,false)) :=
    fun p => bad (mms_pack_slots_perm (by
      change List.Perm ((B ++ D) ++ A) ((A ++ B) ++ D)
      rw [List.append_assoc A B D]; exact List.perm_append_comm) p)
  have rotate (t : ℕ) (ht : win (A ++ A ++ B ++ List.replicate t (c,false))) :
      win (A ++ A ++ B ++ List.replicate (t+1) (c,false)) := by
    let E := List.replicate t (c,false)
    have p : win ((A ++ B) ++ (A ++ E)) :=
      mms_pack_slots_perm (by
        simp only [List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)) ht
    have q := mms_replace_wins h c k (k+(k+1)) (by omega) fC p
    let H := List.replicate (t+1) (c,false)
    have u : win ((A ++ D) ++ (D ++ H)) := by
      apply mms_pack_slots_perm _ q
      dsimp [D,A,H,E]
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append,List.count_replicate]
      split_ifs <;> omega
    have v := mms_replace_wins h b k (k+k) (by omega) fB u
    rw [List.replicate_add] at v
    have w : win ((B ++ D) ++ (B ++ H)) := by
      apply mms_pack_slots_perm _ v
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
    have z := mms_replace_wins h a k (k+k) (by omega) fA w
    rw [List.replicate_add] at z
    simpa only [A,H,List.append_assoc] using z
  have all (t : ℕ) : win (A ++ A ++ B ++ List.replicate t (c,false)) := by
    induction t with
    | zero => simpa using start
    | succ t ih => exact rotate t ih
  have hlast : win (A ++ (A ++ B ++ D)) := by
    simpa only [List.append_assoc,D] using all k
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := mms_pack_slots_split hlast
  exact bad (mms_pack_slots_mono hr (Finset.subset_univ _) (Finset.Subset.refl _))

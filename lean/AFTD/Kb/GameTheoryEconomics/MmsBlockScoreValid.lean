import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsBlockScore
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_block_score_valid

Topic: fair_division   Node: 8bd8e50fbe1f

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Class scores are normalized, monotone and subadditive.
-/

theorem mms_block_score_valid {m n : ℕ} {P : Fin m → Fin n}
    {W : Fin n → Finset (Fin m) → Prop}
    (h : ∀ j, mms_self_dual (bundle_of P j) (W j)) :
    mms_block_score P W ∅ = 0 ∧ is_monotone_valuation (mms_block_score P W) ∧
      ∀ S T, mms_block_score P W (S ∪ T) ≤ mms_block_score P W S + mms_block_score P W T := by
  classical
  let v := mms_block_score P W
  have h0 : v ∅ = 0 := by simp [v, mms_block_score]
  have lo (S : Finset (Fin m)) (hs : S ≠ ∅) : 1 ≤ v S := by
    unfold v mms_block_score
    rw [if_neg hs]
    split_ifs <;> norm_num
  have win (S : Finset (Fin m)) (hs : S ≠ ∅) {j} (hw : W j S) : 2 ≤ v S := by
    unfold v mms_block_score
    rw [if_neg hs, if_pos (show ∃ k, W k S from ⟨j, hw⟩)]
    split <;> norm_num
  refine ⟨h0, ⟨le_of_eq h0.symm, ?_⟩, ?_⟩
  · intro S T hst
    by_cases ht : T = ∅
    · have e : S = ∅ := Finset.Subset.antisymm (by simpa only [ht] using hst) (Finset.empty_subset _)
      rw [e, ht]
    change v S ≤ v T
    have lt' := lo T ht
    conv_lhs => unfold v mms_block_score
    split
    · linarith
    split
    · rename_i hfull
      obtain ⟨j, hj⟩ := hfull
      have hh : ∃ k, bundle_of P k ⊆ T := ⟨j, hj.trans hst⟩
      simp [v, mms_block_score, ht, hh]
    split
    · rename_i hw
      obtain ⟨j,hj⟩ := hw
      exact win T ht ((h j).1 _ _ hst hj)
    · exact lt'
  · intro S T
    change v (S ∪ T) ≤ v S + v T
    by_cases hs : S = ∅
    · simp [hs, h0]
    by_cases ht : T = ∅
    · simp [ht, h0]
    have ls := lo S hs
    have lt' := lo T ht
    conv_lhs => unfold v mms_block_score
    split
    · linarith
    split
    · rename_i hfull
      obtain ⟨j,hj⟩ := hfull
      by_cases hw : W j S
      · linarith [win S hs hw]
      have hd : W j (bundle_of P j \ S) :=
        Classical.byContradiction fun hn => hw (((h j).2 S).mpr hn)
      have he : bundle_of P j \ S ⊆ T := by
        intro x hx
        obtain ⟨hx',hn⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hj hx')).resolve_left hn
      linarith [win T ht ((h j).1 _ _ he hd)]
    split <;> linarith

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsBlockScore
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_block_score_threshold

Topic: fair_division   Node: 8326c9b5a163

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A bundle clears the half-share threshold for the class score exactly when it wins at least one class.
-/

theorem mms_block_score_threshold {m n : ℕ} (hn : 0 < n) {P : Fin m → Fin n}
    {W : Fin n → Finset (Fin m) → Prop}
    (h : ∀ j, mms_self_dual (bundle_of P j) (W j)) (S : Finset (Fin m)) :
    (1 / 2 : ℝ) * maximin_share (mms_block_score P W) n ≤ mms_block_score P W S ↔ ∃ j, W j S := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm : maximin_share (mms_block_score P W) n = 3 := by
    unfold maximin_share
    apply le_antisymm
    · apply ciSup_le
      intro Q
      apply le_trans (ciInf_le (Finite.bddBelow_range _) (⟨0, hn⟩ : Fin n))
      unfold mms_block_score
      split_ifs <;> norm_num
    · apply le_trans _ (le_ciSup (Finite.bddAbove_range _) P)
      apply le_ciInf
      intro j
      have ne := (mms_self_dual_full (h j)).2.2.ne_empty
      have e : ∃ k, bundle_of P k ⊆ bundle_of P j := ⟨j, Finset.Subset.refl _⟩
      simp [mms_block_score, ne, e]
  rw [hm]
  by_cases hs : S = ∅
  · subst S
    have hlo : ¬ ∃ j, W j ∅ := fun ⟨j,hj⟩ => (mms_self_dual_full (h j)).1 hj
    norm_num [mms_block_score, hlo]
  by_cases hfull : ∃ k, bundle_of P k ⊆ S
  · obtain ⟨k, hk⟩ := hfull
    have hw : ∃ j, W j S := ⟨k, (h k).1 _ _ hk (mms_self_dual_full (h k)).2.1⟩
    have e : ∃ j, bundle_of P j ⊆ S := ⟨k, hk⟩
    norm_num [mms_block_score, hs, e, hw]
  by_cases hw : ∃ j, W j S <;> norm_num [mms_block_score, hs, hfull, hw]

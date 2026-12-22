import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveMmsGuarantee
import AFTD.Kb.GameTheoryEconomics.MmsBlockSelection
import AFTD.Kb.GameTheoryEconomics.MmsBlockScoreValid
import AFTD.Kb.GameTheoryEconomics.MmsBlockScoreThreshold
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.MmsBlockScore
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_half_mms_iff_block_selection

Topic: fair_division   Node: 7110b3d23aec

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For any positive n, universal half-MMS for normalized monotone subadditive valuations is equivalent to finding a simultaneous winning allocation for every profile of n partitions each equipped with one monotone self-dual rule per class.
-/

theorem subadditive_half_mms_iff_block_selection {n : ℕ} (hn : 0 < n) :
    subadditive_mms_guarantee (1 / 2) n ↔ mms_block_selection n := by
  constructor
  · intro h m P W hw
    obtain ⟨σ, hσ⟩ := h m (fun i => mms_block_score (P i) (W i))
      (fun i => mms_block_score_valid (hw i))
    exact ⟨σ, fun i => (mms_block_score_threshold hn (hw i) _).mp (hσ i)⟩
  · intro h m v hv
    by_cases he : ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty
    · choose P hp using fun i =>
        (mms_partition_or_zero hn (hv i).1 (hv i).2.1).1 he
      have heach : ∀ i j, ∃ W, mms_self_dual (bundle_of (P i) j) W ∧
          ∀ S, W S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
        fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
      choose W hw hval using heach
      obtain ⟨σ, hσ⟩ := h m P W hw
      refine ⟨σ, fun i => ?_⟩
      obtain ⟨j, hj⟩ := hσ i
      exact le_trans (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (hval i j _ hj)
    · refine ⟨fun _ => ⟨0, hn⟩, fun i => ?_⟩
      have hi := (mms_partition_or_zero hn (hv i).1 (hv i).2.1).2 he
      apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
      rw [(hv i).1]
      linarith

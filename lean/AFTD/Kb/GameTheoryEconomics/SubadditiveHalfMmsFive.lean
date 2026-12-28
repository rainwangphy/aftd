import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveMmsGuarantee
import AFTD.Kb.GameTheoryEconomics.MmsFiveSelfDualRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_half_mms_five

Topic: fair_division   Node: b86762765850

Provenance: helper lemma. First case beyond four agents, which is arXiv:2502.05141

For five agents with normalized monotone subadditive valuations over finitely many indivisible goods there is a complete allocation in which each agent gets at least half of their maximin share.
-/

theorem subadditive_half_mms_five :
    subadditive_mms_guarantee (1 / 2) 5 := by
  classical
  intro m v hv
  by_cases he : ∃ P : Fin m → Fin 5, ∀ j, (bundle_of P j).Nonempty
  · choose P hp using fun i => (mms_partition_or_zero (n := 5) (by decide)
      (hv i).1 (hv i).2.1).1 he
    have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
        ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
      fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
    choose R hr hval using hh
    let C := fun i j => bundle_of (P i) j
    let W := fun i S => ∃ j, R i j S
    have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
      intro j k hjk
      exact Finset.disjoint_left.mpr fun _ hx hy => hjk
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have ok : ∀ i j X, X ⊆ C i j → R i j X → W i X := fun _ j _ _ h => ⟨j,h⟩
    have p := mms_five_self_dual_rainbow hd hr ok
    obtain ⟨σ,z⟩ := mms_slots_to_allocation (W := W) (T := @id (Fin 5)) (by decide) p
    refine ⟨σ,fun i => ?_⟩
    obtain ⟨S,s,j,w⟩ := z i
    exact (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      ((hval i j S w).trans ((hv i).2.1.2 _ _ s))
  · refine ⟨fun _ => 0, fun i => ?_⟩
    have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
    apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
    rw [(hv i).1]
    linarith

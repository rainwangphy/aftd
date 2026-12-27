import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFourFourTwoRainbow
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsMinimumFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFourFourOne
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeDoubles
import AFTD.Kb.GameTheoryEconomics.MmsDenseMinimumFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsDenseGridOfFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreePairs
import AFTD.Kb.GameTheoryEconomics.MmsCompleteGridOrRainbow
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFivePair
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveGrid

/-!
# subadditive_half_mms_five_41

Topic: fair_division   Node: 26d9cbf5fd4c

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/density.md and full_grid.md, experiments 83569, 83623 and 83626. Builds on the structural pair argument and subadditive_half_mms_five_pair.

For five normalized monotone subadditive real valuations on a finite set of goods, if there are at most 41 goods then some allocation gives each agent at least half their five-way maximin share.
-/

open Finset

theorem subadditive_half_mms_five_41 (m : ℕ) (hm : m ≤ 41)
    (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i) := by
  classical
  by_contra no
  have he : ∃ P : Fin m → Fin 5, ∀ j, (bundle_of P j).Nonempty := by
    by_contra z
    apply no
    refine ⟨fun _ => 0, fun i => ?_⟩
    have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 z
    apply le_trans _ ((hv i).2.1.2 ∅ _ (empty_subset _))
    rw [(hv i).1]
    linarith
  choose P hp using fun i => (mms_partition_or_zero (n := 5) (by decide)
    (hv i).1 (hv i).2.1).1 he
  have b := ((subadditive_half_mms_five_grid m v hv P hp).resolve_left no).1
  omega

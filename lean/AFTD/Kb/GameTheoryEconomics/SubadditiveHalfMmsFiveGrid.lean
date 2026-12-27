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

/-!
# subadditive_half_mms_five_grid

Topic: fair_division   Node: 1428953e0f6d

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/density.md and full_grid.md, experiments 83569, 83623 and 83626. Builds on the structural pair argument and subadditive_half_mms_five_pair.

For five normalized monotone subadditive real valuations on a finite set of goods, fix for each agent a partition into five nonempty bundles each worth at least that agent’s five-way maximin share. Then either there is an allocation giving each agent at least half their five-way share, or there are at least 42 goods and two agents such that every part of one chosen partition meets every part of the other.
-/

open Finset

theorem subadditive_half_mms_five_grid (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (P : Fin 5 → Fin m → Fin 5)
    (hp : ∀ i j, (bundle_of (P i) j).Nonempty ∧ maximin_share (v i) 5 ≤ v i (bundle_of (P i) j)) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
      42 ≤ m ∧ ∃ a b : Fin 5, a ≠ b ∧
        ∀ i j, ¬ Disjoint (bundle_of (P a) i) (bundle_of (P b) j) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro no
  have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
      ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
    fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
  choose R hr hval using hh
  let C := fun i j => bundle_of (P i) j
  let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
  have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
    intro j k hjk
    exact disjoint_left.mpr fun _ hx hy => hjk
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have ok : ∀ i S, W i S → (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S := by
    rintro i S ⟨j,_,r⟩
    exact (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      (hval i j S r)
  have small : ∀ i j S, S ⊆ C i j → R i j S → 3 ≤ S.card := by
    intro i j S s r
    by_contra! b
    exact no (subadditive_half_mms_five_pair m v hv ⟨i,S,by omega,ok i S ⟨j,s,r⟩⟩)
  apply (mms_complete_grid_or_rainbow hd hr small).resolve_left
  intro p
  apply no
  obtain ⟨σ,z⟩ := mms_slots_to_allocation (W := W) (T := @id (Fin 5)) (by decide) p
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨S,s,w⟩ := z i
  exact le_trans (ok i S w) ((hv i).2.1.2 _ _ s)

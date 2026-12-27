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
import AFTD.Kb.GameTheoryEconomics.MmsRestrictedSpareSquare
import AFTD.Kb.GameTheoryEconomics.MmsForcedGridAndNine
import AFTD.Kb.GameTheoryEconomics.MmsSquareWithSpareToNine
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsFiveDoublePivot
import AFTD.Kb.GameTheoryEconomics.MmsThreeQuotaRigidity
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeTypesOneFewer
import AFTD.Kb.GameTheoryEconomics.MmsFullGridAllPairs
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_half_mms_five_all_pairs

Topic: fair_division   Node: f28bfa968ddf

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/two_grids.md. Combines the pair descent in mms_disjoint_pairs_five_four with the new local square and the directed 422 proof. The strong edge proof adapts mms_four_two_two_strict_exchange. Compare the AFTD four-candidate result 2026-12-23-op-4106-12 and the previous grid and disjoint-pair tests.

For five normalized monotone subadditive real valuations on a finite set choose for each agent a maximizing five-way partition with nonempty parts. Either some allocation gives all agents at least half their own maximin shares, or for every ordered pair of distinct agents both conclusions hold. All 25 pairs of their parts intersect. There is an allocation into nine bundles giving five to the first agent and four to the second such that each bundle, even after intersection with some part of the receiving agent’s chosen partition, is worth at least half their own five-way maximin share. The part can depend on the bundle.
-/

open Finset

theorem subadditive_half_mms_five_all_pairs (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (P : Fin 5 → Fin m → Fin 5)
    (hp : ∀ i j, (bundle_of (P i) j).Nonempty ∧ maximin_share (v i) 5 ≤ v i (bundle_of (P i) j)) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
      ∀ a b : Fin 5, a ≠ b →
        (∀ i j, ¬ Disjoint (bundle_of (P a) i) (bundle_of (P b) j)) ∧
        ∃ σ : Fin m → Fin 9, ∀ z : Fin 9,
          let t := if z.val < 5 then a else b
          ∃ j, (1/2 : ℝ) * maximin_share (v t) 5 ≤
            v t (bundle_of (P t) j ∩ bundle_of σ z) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro no
  have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
      ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
    fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
  choose R hr hval using hh
  let C := fun i j => bundle_of (P i) j
  let W := fun i S => ∃ j, R i j S
  have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
    intro j k hjk
    exact disjoint_left.mpr fun _ hx hy => hjk
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have ok : ∀ i S, W i S → (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S := by
    rintro i S ⟨j,r⟩
    exact (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      (hval i j S r)
  have big := mms_full_grid_all_pairs hd hr
  rcases big with p|p
  · exfalso
    apply no
    obtain ⟨σ,z⟩ := mms_slots_to_allocation (W := W) (T := @id (Fin 5)) (by decide) p
    refine ⟨σ,fun i => ?_⟩
    obtain ⟨S,s,w⟩ := z i
    exact le_trans (ok i S w) ((hv i).2.1.2 _ _ s)
  intro a b ab
  obtain ⟨g,x⟩ := p a b ab
  let t : Fin 9 → Fin 5 := fun z => if z.val < 5 then a else b
  obtain ⟨σ,z⟩ := mms_slots_to_allocation (W := W) (T := t) (by decide) x
  refine ⟨g,σ,fun l => ?_⟩
  obtain ⟨S,s,j,w⟩ := z l
  have y := (hr (t l) j).1 _ _ s w
  exact ⟨j,ok (t l) _ ⟨j,(mms_self_dual_local (hr (t l) j) _).mpr y⟩⟩

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreePairs
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_or_three_pairs

Topic: fair_division   Node: a4ada92cfa3b

Provenance: original. Related work: Structural alternative for the five-agent case of OP-4106 in arXiv:2612.31277 §4. Compare the four-agent result of arXiv:2502.05141.

For every natural m and five normalized monotone subadditive real valuations on subsets of Fin m, either a complete allocation gives all five agents half their respective five-way maximin shares or three distinct agents i,j,k have a complete allocation into six bundles, of which two are worth at least half the five-way maximin share to i, two to j, and two to k, respectively.
-/

theorem subadditive_half_mms_five_or_three_pairs (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∃ σ : Fin m → Fin 6, ∀ z, (1/2 : ℝ) * maximin_share (v (![i,i,j,j,k,k] z)) 5 ≤
        v (![i,i,j,j,k,k] z) (bundle_of σ z) := by
  classical
  by_cases he : ∃ P : Fin m → Fin 5, ∀ j, (bundle_of P j).Nonempty
  · choose P hp using fun i => (mms_partition_or_zero (n := 5) (by decide)
      (hv i).1 (hv i).2.1).1 he
    have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
        ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
      fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
    choose R hr hval using hh
    let C := fun i j => bundle_of (P i) j
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
      intro j k hjk
      exact Finset.disjoint_left.mpr fun _ hx hy => hjk
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have convertPacking {n : ℕ} (hn : 0 < n) (T : Fin n → Fin 5)
        (pack : mms_pack_slots W ∅ Finset.univ (List.ofFn fun z => (T z,false))) :
        ∃ σ : Fin m → Fin n, ∀ z,
          (1/2 : ℝ) * maximin_share (v (T z)) 5 ≤ v (T z) (bundle_of σ z) := by
      obtain ⟨σ,hs⟩ := mms_slots_to_allocation (T := T) hn pack
      refine ⟨σ,fun z => ?_⟩
      obtain ⟨S,hS,j,_,hw⟩ := hs z
      exact (mul_le_mul_of_nonneg_left (hp (T z) j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
        ((hval (T z) j _ hw).trans ((hv (T z)).2.1.2 _ _ hS))
    rcases mms_five_or_three_pairs hd hr with p | ⟨i,j,k,hij,hik,hjk,p⟩
    · exact Or.inl (convertPacking (by decide) (fun i : Fin 5 => i) p)
    · exact Or.inr ⟨i,j,k,hij,hik,hjk,convertPacking (by decide) ![i,i,j,j,k,k] p⟩
  · left
    refine ⟨fun _ => 0, fun i => ?_⟩
    have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
    apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
    rw [(hv i).1]
    linarith

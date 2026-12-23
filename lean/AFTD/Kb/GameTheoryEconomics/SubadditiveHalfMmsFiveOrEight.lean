import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEight
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_or_eight

Topic: fair_division   Node: 0e93bf6c1743

Provenance: original. Related work: Necessary condition for a counterexample to the five-agent case of OP-4106, arXiv:2612.31277 §4. The benchmark in both conclusions uses five classes.

For five normalized monotone subadditive real valuations on subsets of Fin m, for any natural m, either a complete allocation gives every agent half its five-way maximin share, or there is an allocation to eight slots with a map from the slots to the agents, with repetitions allowed. Each slot has value for its assigned agent at least half that agent’s five-way maximin share.
-/

theorem subadditive_half_mms_five_or_eight (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
    ∃ (T : Fin 8 → Fin 5) (σ : Fin m → Fin 8), ∀ z,
      (1/2 : ℝ) * maximin_share (v (T z)) 5 ≤ v (T z) (bundle_of σ z) := by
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
    rcases mms_five_or_eight hd hr with p | ⟨T,p⟩
    · exact Or.inl (convertPacking (by decide) (fun i : Fin 5 => i) p)
    · exact Or.inr ⟨T,convertPacking (by decide) T p⟩
  · left
    refine ⟨fun _ => 0, fun i => ?_⟩
    have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
    apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
    rw [(hv i).1]
    linarith

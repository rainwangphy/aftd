import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeThreeTwo
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoSeventy
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_three_three_two

Topic: fair_division   Node: ff86457bb9da

Provenance: original. Related work: OP-4106, IN-3060. Toward subadditive_half_mms_five. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the 34-good result 2026-12-27-op-4106-2, subadditive_half_mms_five_41 and subadditive_half_mms_five_eight_on_three. See state/campaigns/subadditive_half_mms_five/mixed.md and cycle332.md.

For every natural number m and every family v of five normalized monotone subadditive real valuations on the subsets of Fin m, either there exists an allocation of all goods to the five agents giving each at least half of their five-way maximin share, or both of the following hold. First, m is at least 70. Second, there are three pairwise distinct agents a, b, c, a recipient function T from the eight slots to the five agents, and an allocation of all goods to the eight slots, such that T is the list a,a,a,b,b,b,c,c in that order and every slot separately is worth at least half the original five-way maximin share of its recipient.
-/

theorem subadditive_half_mms_five_three_three_two (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
    (70 ≤ m ∧ ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ (T : Fin 8 → Fin 5) (σ : Fin m → Fin 8),
        T = ![a,a,a,b,b,b,c,c] ∧
        ∀ z, (1/2 : ℝ) * maximin_share (v (T z)) 5 ≤ v (T z) (bundle_of σ z)) := by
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
    have ok : ∀ i j X, X ⊆ C i j → R i j X → W i X := fun _ j _ s r => ⟨j,s,r⟩
    rcases mms_five_or_three_three_two hd hr ok with p|⟨a,b,c,ab,ac,bc,p⟩
    · exact Or.inl (convertPacking (by decide) (fun i : Fin 5 => i) p)
    rcases mms_three_three_two_seventy hd hr ok Finset.univ a b c ab ac bc p with rainbow|size
    · exact Or.inl (convertPacking (by decide) (fun i : Fin 5 => i) rainbow)
    have bound : 70 ≤ m := by simpa using size
    refine .inr ⟨bound,a,b,c,ab,ac,bc,?_⟩
    obtain ⟨σ,vσ⟩ := convertPacking (n := 8) (by decide) ![a,a,a,b,b,b,c,c] p
    exact ⟨_,σ,rfl,vσ⟩
  · left
    refine ⟨fun _ => 0, fun i => ?_⟩
    have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
    apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
    rw [(hv i).1]
    linarith

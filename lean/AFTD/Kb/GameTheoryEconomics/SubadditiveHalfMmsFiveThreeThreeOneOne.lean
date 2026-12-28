import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeOneOneRainbow
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveTriples
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_three_three_one_one

Topic: fair_division   Node: c9ec7393abb8

Provenance: original. Related work: OP-4106, IN-3060. See state/campaigns/subadditive_half_mms_five/guarded.md. Compare arXiv:2502.05141 and arXiv:2612.31277 §4, subadditive_half_mms_five_triples and the seven-slot test with a qualifying remainder in subadditive_half_mms_five_seven_remainder.

For any natural m consider five normalized monotone subadditive real valuations on subsets of Fin m. Suppose there are four pairwise distinct agents a,b,c,d and a complete allocation into eight slots with recipient list a,a,a,b,b,b,c,d in that order. Each slot separately has value at least half the recipient’s own five-way maximin share. Then some complete allocation gives every agent at least half their own five-way maximin share.
-/

theorem subadditive_half_mms_five_three_three_one_one (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (packs : ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∃ σ : Fin m → Fin 8, ∀ z, (1/2 : ℝ) * maximin_share (v (![a,a,a,b,b,b,c,d] z)) 5 ≤
        v (![a,a,a,b,b,b,c,d] z) (bundle_of σ z)) :
    ∃ τ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of τ i) := by
  classical
  by_cases he : ∃ P : Fin m → Fin 5, ∀ j, (bundle_of P j).Nonempty
  · choose P hp using fun i => (mms_partition_or_zero (n := 5) (by decide)
      (hv i).1 (hv i).2.1).1 he
    have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
        ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
      fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
    choose R hr hval using hh
    let C := fun i j => bundle_of (P i) j
    let W := fun i S => (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
    have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
      intro j k hjk
      exact Finset.disjoint_left.mpr fun _ hx hy => hjk
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have ok : ∀ i j X, X ⊆ C i j → R i j X → W i X := by
      intro i j X _ r
      exact (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
        (hval i j X r)
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,σ,hs⟩ := packs
    have dd : Pairwise fun i j => Disjoint (bundle_of σ i) (bundle_of σ j) := by
      intro i j ij
      exact Finset.disjoint_left.mpr fun _ hx hy => ij
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have p := MmsCube.ofAssignment (W := W) ![a,a,a,b,b,b,c,d] (bundle_of σ)
      Finset.univ (fun _ => Finset.subset_univ _) hs dd
    have r := mms_three_three_one_one_rainbow hd hr ok Finset.univ a b c d ab ac ad bc bd cd p
    obtain ⟨τ,t⟩ := mms_slots_to_allocation (W := W) (T := fun i : Fin 5 => i) (by decide) r
    refine ⟨τ,fun i => ?_⟩
    obtain ⟨X,x,w⟩ := t i
    exact le_trans w ((hv i).2.1.2 _ _ x)
  refine ⟨fun _ => 0, fun i => ?_⟩
  have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
  apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
  rw [(hv i).1]
  linarith

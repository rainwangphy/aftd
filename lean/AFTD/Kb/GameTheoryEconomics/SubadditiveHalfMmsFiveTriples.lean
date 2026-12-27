import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_triples

Topic: fair_division   Node: f729a5297a98

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Strengthen the condition in subadditive_half_mms_pair_orientation for five agents. See state/campaigns/subadditive_half_mms_five/cube.md and experiment 83101.

For every natural number m and five normalized monotone subadditive real valuations on subsets of the m goods, suppose there exist three distinct agents a, b, c and a complete allocation of the goods into nine bundles with recipients a,a,a,b,b,b,c,c,c, where every bundle is worth at least half its recipient’s five-way maximin share. Then there is a complete allocation into five bundles giving each agent at least half their five-way maximin share. Normalized means zero on the empty set.
-/

namespace MmsCube
open Finset

theorem ofAssignment {m n : ℕ} {W : Fin 5 → Finset (Fin m) → Prop}
    (t : Fin n → Fin 5) (f : Fin n → Finset (Fin m)) (G : Finset (Fin m))
    (s : ∀ i, f i ⊆ G) (w : ∀ i, W (t i) (f i))
    (d : Pairwise fun i j => Disjoint (f i) (f j)) :
    mms_pack_slots W ∅ G (List.ofFn fun i => (t i,false)) := by
  induction n generalizing G with
  | zero => rw [List.ofFn_zero]; trivial
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨f 0,s 0,w 0,by simp,ih (fun i => t i.succ) (fun i => f i.succ) _
      (fun i => subset_sdiff.mpr ⟨s _,d (Fin.succ_ne_zero i)⟩)
      (fun i => w _) (fun _ _ ne => d (Fin.succ_injective _ |>.ne ne))⟩

end MmsCube

theorem subadditive_half_mms_five_triples (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (packs : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ σ : Fin m → Fin 9, ∀ z, (1/2 : ℝ) * maximin_share (v (![a,a,a,b,b,b,c,c,c] z)) 5 ≤
        v (![a,a,a,b,b,b,c,c,c] z) (bundle_of σ z)) :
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
    obtain ⟨a,b,c,ab,ac,bc,σ,hs⟩ := packs
    have dd : Pairwise fun i j => Disjoint (bundle_of σ i) (bundle_of σ j) := by
      intro i j ij
      exact Finset.disjoint_left.mpr fun _ hx hy => ij
        ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have p := MmsCube.ofAssignment (W := W) ![a,a,a,b,b,b,c,c,c] (bundle_of σ)
      Finset.univ (fun _ => Finset.subset_univ _) hs dd
    have r := mms_three_triples_rainbow hd hr ok Finset.univ a b c ab ac bc p
    obtain ⟨τ,t⟩ := mms_slots_to_allocation (W := W) (T := fun i : Fin 5 => i) (by decide) r
    refine ⟨τ,fun i => ?_⟩
    obtain ⟨X,x,w⟩ := t i
    exact le_trans w ((hv i).2.1.2 _ _ x)
  refine ⟨fun _ => 0, fun i => ?_⟩
  have hi := (mms_partition_or_zero (n := 5) (by decide) (hv i).1 (hv i).2.1).2 he
  apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
  rw [(hv i).1]
  linarith

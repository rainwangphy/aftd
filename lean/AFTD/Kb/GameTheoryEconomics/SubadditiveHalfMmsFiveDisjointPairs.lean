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
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveEveryTriple
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveTriples

/-!
# subadditive_half_mms_five_disjoint_pairs

Topic: fair_division   Node: 6534b0fc11b2

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

For every natural number m and five normalized monotone subadditive real valuations of subsets of the m goods, either some complete allocation gives all five agents half their respective five-way maximin shares, or both following properties hold. Every pair of distinct agents has a partition into eight bundles, four per agent. For any two disjoint pairs of distinct agents, one of the two pairs has a partition into nine bundles giving five to its first member and four to its second, and a possibly different partition into nine bundles with these counts reversed. Every bundle in these partitions is separately worth at least half its recipient’s five-way maximin share. Normalization means zero on the empty set.
-/

namespace MmsSpares
open MmsCube Finset MmsNext MmsGuard

theorem others (d e : I) (de : d ≠ e) : ∃ a b c : I, Roles a b c d e := by
  obtain ⟨a,da,ea⟩ := (show ∀ d e : I, ∃ a, d ≠ a ∧ e ≠ a by decide) d e
  obtain ⟨b,db,eb,ab⟩ := (show ∀ d e a : I, ∃ b, d ≠ b ∧ e ≠ b ∧ a ≠ b by decide) d e a
  obtain ⟨c,_,dc,ec,ac,bc⟩ := missing de da db ea eb ab
  exact ⟨a,b,c,⟨ab,ac,da.symm,ea.symm,bc,db.symm,eb.symm,dc.symm,ec.symm,de⟩⟩

end MmsSpares

open MmsCube MmsSpares Finset MmsNext MmsGuard

theorem subadditive_half_mms_five_disjoint_pairs (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    let Q := fun (k : ℕ) (i j : Fin 5) =>
      ∃ σ : Fin m → Fin (k+4), ∀ z : Fin (k+4),
        let t := if z.val < k then i else j
        (1/2 : ℝ) * maximin_share (v t) 5 ≤ v t (bundle_of σ z)
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
      ((∀ i j, i ≠ j → Q 4 i j) ∧
       (∀ a b d e, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
         (Q 5 a b ∧ Q 5 b a) ∨ (Q 5 d e ∧ Q 5 e d))) := by
  classical
  intro Q
  apply or_iff_not_imp_left.mpr
  intro no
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
  have hh : ∀ i j, ∃ R, mms_self_dual (bundle_of (P i) j) R ∧
      ∀ S, R S → (1 / 2 : ℝ) * v i (bundle_of (P i) j) ≤ v i S :=
    fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hp i j).1
  choose R hr hval using hh
  let C := fun i j => bundle_of (P i) j
  let W := fun i S => (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
  have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
    intro j k hjk
    exact disjoint_left.mpr fun _ hx hy => hjk
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have ok : ∀ i j X, X ⊆ C i j → R i j X → W i X := by
    intro i j X _ r
    exact (mul_le_mul_of_nonneg_left (hp i j).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      (hval i j X r)
  have finish (k : ℕ) (t : Fin k → I) (pos : 0 < k)
      (h : mms_pack_slots W ∅ univ (List.ofFn fun i => (t i,false))) :
      ∃ σ : Fin m → Fin k, ∀ i, W (t i) (bundle_of σ i) := by
    obtain ⟨σ,s⟩ := mms_slots_to_allocation pos h
    refine ⟨σ,fun i => ?_⟩
    obtain ⟨X,x,w⟩ := s i
    exact le_trans w ((hv _).2.1.2 _ _ x)
  have h : Counter W C R := ⟨hd,hr,ok,fun p => no (finish 5 id (by decide) p)⟩
  have sq (d e : I) (de : d ≠ e) : Square W d e univ := by
    obtain ⟨a,b,c,n⟩ := others d e de
    obtain ⟨σ,hs⟩ := (subadditive_half_mms_five_every_triple m v hv).resolve_left no a b c n.1
    have dd : Pairwise fun i j => Disjoint (bundle_of σ i) (bundle_of σ j) := by
      intro i j ij
      exact disjoint_left.mpr fun _ hx hy => ij
        ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    exact squareOf222 h n (MmsCube.ofAssignment (W := W) ![a,a,b,b,c,c] (bundle_of σ)
      univ (fun _ => subset_univ _) hs dd)
  have big (i j : I) (p : MmsNext.P W univ [i,i,i,i,i,j,j,j,j]) : Q 5 i j :=
    finish 9 (fun z => if z.val < 5 then i else j) (by decide) p
  refine ⟨fun i j ij => finish 8 (fun z => if z.val < 4 then i else j) (by decide) (sq i j ij),?_⟩
  intro a b d e ab ad ae bd be de
  obtain ⟨c,_,ac,bc,dc,ec⟩ := missing ab ad ae bd be de
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,dc.symm,ec.symm,de⟩
  rcases bothPairs h n (sq a b ab) with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨big a b x,big b a y⟩
  exact .inr ⟨big d e x,big e d y⟩

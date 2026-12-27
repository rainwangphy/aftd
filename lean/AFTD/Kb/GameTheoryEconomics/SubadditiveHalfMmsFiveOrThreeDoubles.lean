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
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveEveryTriple
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveTriples

/-!
# subadditive_half_mms_five_or_three_doubles

Topic: fair_division   Node: c25d72d2b67d

Provenance: original. Related work: OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/extras.md and seven.md, experiments 83503 and 83504.

For every finite set of goods and five monotone subadditive real valuations vanishing on the empty set, either there is an allocation giving each agent half of their five-way maximin share or the following holds. After relabelling agents as a,b,c,d,e, there are five disjoint bundles for a,a,b,b,c. The remaining goods support two disjoint bundles for d and separately two disjoint bundles for e. Each individual bundle meets its recipient’s half-share threshold at the original five-way benchmark.
-/

open MmsCube MmsSpares Finset MmsNext MmsGuard

theorem subadditive_half_mms_five_or_three_doubles (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
      ∃ a b c d e : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ ∃ B : Fin 5 → Finset (Fin m),
        (Pairwise fun j k => Disjoint (B j) (B k)) ∧
        (∀ j : Fin 5,
          let i := ![a,a,b,b,c] j
          (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (B j)) ∧
        ∀ t, t = d ∨ t = e → ∃ X Y : Finset (Fin m), Disjoint X Y ∧
          (∀ j, Disjoint (B j) (X ∪ Y)) ∧
          (1/2 : ℝ) * maximin_share (v t) 5 ≤ v t X ∧
          (1/2 : ℝ) * maximin_share (v t) 5 ≤ v t Y := by
  classical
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
    obtain ⟨a,b,c,n⟩ := selectThree d e de
    obtain ⟨σ,hs⟩ := (subadditive_half_mms_five_every_triple m v hv).resolve_left no a b c n.1
    have dd : Pairwise fun i j => Disjoint (bundle_of σ i) (bundle_of σ j) := by
      intro i j ij
      exact disjoint_left.mpr fun _ hx hy => ij
        ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    exact squareOf222 h n (MmsCube.ofAssignment (W := W) ![a,a,b,b,c,c] (bundle_of σ)
      univ (fun _ => subset_univ _) hs dd)
  obtain ⟨a,b,c,d,e,⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩,S,p,q,r⟩ :=
    sevenFromSquare h (by decide : (0 : I) ≠ 1) (sq 0 1 (by decide))
  obtain ⟨B,wb,off⟩ := MmsCube.unpack (G := S) W (![a,a,b,b,c] : Fin 5 → I) p
  refine ⟨a,b,c,d,e,ab,ac,ad,ae,bc,bd,be,cd,ce,de,B,off,fun j => (wb j).2,?_⟩
  intro t ht
  have two : MmsNext.P W (univ \ S) [t,t] := by
    rcases ht with rfl|rfl
    · exact q
    exact r
  obtain ⟨X,xs,x,_,Y,ys,y,_,_⟩ := two
  exact ⟨X,Y,disjoint_sdiff.mono_right ys,fun j =>
    disjoint_sdiff.mono (wb j).1 (union_subset xs (ys.trans sdiff_subset)),x,y⟩

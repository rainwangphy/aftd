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
import AFTD.Kb.GameTheoryEconomics.MmsFourFourOneToFourTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEightOnThree
import AFTD.Kb.GameTheoryEconomics.MmsFiveFourOneRainbow
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeOneOneRainbow
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeThreeTwo

/-!
# mms_mixed_square_split_to_three_three_two

Topic: fair_division   Node: e98c394033c8

Provenance: helper lemma. OP-4106, IN-3060. Mixed-rank case of the fixed-class descent toward subadditive_half_mms_five after mms_five_or_eight_on_three. See state/campaigns/subadditive_half_mms_five/mixed.md.

On a finite set five rows have five disjoint classes apiece with monotone self-dual rules. Wins are precisely the accepted subsets of individual classes. Three pairwise disjoint regions X,Y,Z are given. Each of X and Y supports disjoint wins twice each for the same two distinct rows. Z is a win of a third row. Exactly one label of this third row accepts X and exactly two accept Y. Then either all five rows have disjoint wins or some three different rows have disjoint wins with counts 3,3,2.
-/

theorem mms_mixed_square_split_to_three_three_two {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (loc : ∀ i X, W i X → ∃ j, X ⊆ C i j ∧ R i j X)
    (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (X Y Z : Finset α) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (p : mms_pack_slots W ∅ X ([a,a,b,b].map fun t => (t,false)))
    (q : mms_pack_slots W ∅ Y ([a,a,b,b].map fun t => (t,false)))
    (w : W c Z)
    (one : ∃ i, ∀ j, R c j X ↔ j = i)
    (two : ∃ i j, i ≠ j ∧ ∀ l, R c l Y ↔ l = i ∨ l = j) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k,k].map fun t => (t,false)) := by
  exact mms_five_or_three_three_two hd hr ok

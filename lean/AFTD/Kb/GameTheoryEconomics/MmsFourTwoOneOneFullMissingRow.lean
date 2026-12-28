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
import AFTD.Kb.GameTheoryEconomics.MmsOppositeThreeOneHit
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoOneOneFreshLabel
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEightOnThree

/-!
# mms_four_two_one_one_full_missing_row

Topic: fair_division   Node: ea483392c5ea

Provenance: helper lemma. OP-4106, IN-3060. The branch with a fifth-row win outside the repeated slots in mms_four_two_one_one_to_eight_triple.

On a finite set each of five rows has five disjoint classes with monotone self-dual rules. A win is exactly an accepted subset of one class. Disjoint regions S,U support disjoint wins in S with counts four and two on two rows and in U one each on two other rows. Either all five rows can win disjointly, three distinct rows can win disjointly with counts 422 or 332, or every label of the fifth row accepts S.
-/

theorem mms_four_two_one_one_full_missing_row {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (loc : ∀ i X, W i X → ∃ j, X ⊆ C i j ∧ R i j X)
    (d c e a b : Fin 5)
    (ed : e ≠ d) (ec : e ≠ c) (ea : e ≠ a) (eb : e ≠ b)
    (dc : d ≠ c) (da : d ≠ a) (db : d ≠ b) (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b)
    (S U : Finset α)
    (s : mms_pack_slots W ∅ S ([d,d,d,d,c,c].map fun t => (t,false)))
    (u : mms_pack_slots W ∅ U ([a,b].map fun t => (t,false)))
    (off : Disjoint S U) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    (∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (mms_pack_slots W ∅ Finset.univ ([x,x,x,x,y,y,z,z].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([x,x,x,y,y,y,z,z].map fun t => (t,false)))) ∨
    ∀ p, R e p S := by
  exact (mms_five_or_eight_on_three hd hr ok).imp_right Or.inl

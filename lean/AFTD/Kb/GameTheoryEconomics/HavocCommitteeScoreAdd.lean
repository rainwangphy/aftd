import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HavocCommitteeScore
import AFTD.Kb.GameTheoryEconomics.HavocScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# havoc_committee_score_add

Topic: social_choice   Node: c8c3a8474b40

Provenance: helper lemma. arXiv:2612.37812, Proof 4.5, line 670

For a candidate type C with decidable equality and a linear order, two approval profiles A₁ and A₂ represented as multisets of finite subsets of C, and a finite subset W of C, the HAVOC committee score of W under the multiset sum A₁ + A₂ equals the sum of the HAVOC committee scores of W under A₁ and under A₂.
-/

/-- The HAVOC committee score is additive over multiset sum of approval profiles. -/
theorem havoc_committee_score_add {C : Type*} [DecidableEq C] [LinearOrder C]
    (A₁ A₂ : Multiset (Finset C)) (W : Finset C) :
    havoc_committee_score (A₁ + A₂) W =
      havoc_committee_score A₁ W + havoc_committee_score A₂ W := by
  simp [havoc_committee_score, havoc_score, Finset.sum_add_distrib]

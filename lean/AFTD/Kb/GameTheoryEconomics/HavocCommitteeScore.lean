import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HavocScore

/-!
# havoc_committee_score

Topic: social_choice   Node: c3aab3e15d7e

Provenance: formalization of a published result. Source: arXiv:2612.37812, Proof 4.5, line 667

For a candidate type C with decidable equality and a linear order, an approval profile A represented as a multiset of finite subsets of C, and a committee W represented as a finite subset of C, the HAVOC committee score of W in A is the sum over all candidates c in W of the HAVOC score of c in A.
-/

/-- The HAVOC committee score of a committee W in approval profile A is the sum of the candidate scores. -/
def havoc_committee_score {C : Type*} [DecidableEq C] [LinearOrder C]
    (A : Multiset (Finset C)) (W : Finset C) : ℚ := ∑ c ∈ W, havoc_score A c

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# havoc_score

Topic: social_choice   Node: 97b26d0938ec

Provenance: formalization of a published result. Source: arXiv:2612.37812 Section 4.1, Algorithm 1

Given a candidate type C with decidable equality and a linear order, an approval profile A : Multiset (Finset C) of ballots, and a candidate c : C, the HAVOC score of c in A is the sum over all ballots B in A of (1 : ℚ) / ((B.filter (· < c)).card + 1) if c ∈ B, and 0 if c ∉ B.
-/

/-- The total HAVOC score of candidate c in profile A under linear order <. -/
def havoc_score {C : Type*} [DecidableEq C] [LinearOrder C] (A : Multiset (Finset C)) (c : C) : ℚ := (A.map (fun B => if c ∈ B then (1 : ℚ) / ((B.filter (· < c)).card + 1) else 0)).sum

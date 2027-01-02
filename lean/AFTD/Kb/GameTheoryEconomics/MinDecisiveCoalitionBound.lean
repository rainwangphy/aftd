import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe

/-!
# min_decisive_coalition_bound

Topic: social_choice   Node: b3a6aabc93bc

Provenance: formalization of a published result. Source: arXiv:2612.47219, Remark 5

The minimum integer k such that for every finite set of alternatives with at least 5 alternatives and every finite electorate, every responsively efficient and Kelly-strategyproof social choice function admits a decisive coalition of at most k voters, defined as the infimum of all such upper bounds k.
-/

/-- The minimum integer k such that every responsively efficient and Kelly-strategyproof social choice function on at least 5 alternatives admits a decisive coalition of at most k voters. -/
noncomputable def min_decisive_coalition_bound : ℕ :=
  sInf {k : ℕ | admits_decisive_coalition_le k}

import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance
import AFTD.Kb.Tcs.AdWordsAllocation
import AFTD.Kb.Tcs.AdwordsLoad

/-!
# adwords_set_load

Topic: online_algorithms   Node: d2d5ede82abc

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given an AdWords allocation A for an instance I and a subset S : Finset (Fin n) of advertisers, the total load received by S is the sum over all i ∈ S of the load of i, ∑ i ∈ S, adwords_load A i.
-/

/-- The total load assigned to a subset of advertisers. -/
def adwords_set_load {n T : ℕ} {I : DecreasingAdWordsInstance n T} (A : AdWordsAllocation I) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, adwords_load A i

import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance
import AFTD.Kb.Tcs.AdWordsAllocation
import AFTD.Kb.Tcs.AdwordsLoad

/-!
# adwords_total_served

Topic: online_algorithms   Node: df2eaefbc7e5

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given an AdWords allocation A for an instance I, the total demand served by A is the sum over all advertisers i : Fin n of their load, ∑ i, adwords_load A i.
-/

/-- The total demand served by an allocation. -/
def adwords_total_served {n T : ℕ} {I : DecreasingAdWordsInstance n T} (A : AdWordsAllocation I) : ℝ :=
  ∑ i, adwords_load A i

import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance
import AFTD.Kb.Tcs.AdWordsAllocation

/-!
# adwords_load

Topic: online_algorithms   Node: 3f6cd10b2247

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given an AdWords allocation A for an instance I, the load received by an advertiser i : Fin n is the sum of allocations over all rounds t : Fin T, ∑ t, A.x t i.
-/

/-- The total load assigned to an advertiser by an allocation. -/
def adwords_load {n T : ℕ} {I : DecreasingAdWordsInstance n T} (A : AdWordsAllocation I) (i : Fin n) : ℝ :=
  ∑ t, A.x t i

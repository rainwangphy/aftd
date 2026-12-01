import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance

/-!
# adwords_exit_time

Topic: online_algorithms   Node: 24f5804d8f7f

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given a decreasing AdWords instance I over n advertisers Fin n and T rounds Fin T, the exit time of an advertiser i : Fin n is the number of rounds t : Fin T in which i is eligible (i ∈ I.E t).
-/

/-- The exit time of an advertiser: the number of rounds in which the advertiser is eligible. -/
def adwords_exit_time {n T : ℕ} (I : DecreasingAdWordsInstance n T) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => i ∈ I.E t)).card

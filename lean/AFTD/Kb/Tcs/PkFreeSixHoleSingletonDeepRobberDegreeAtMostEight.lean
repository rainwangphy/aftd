import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossEveryExitMissesEachPureType
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfSiteMeetingNonantipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeSixHoleLossDegreeEightForcesTwoPureExits
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightExitsPureOrHittingASiteWins
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightDisjointNonpureExitWins
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightLossAllExitsPureOrAlternating
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_singleton_deep_robber_degree_at_most_eight

Topic: graphs   Node: 63bb21f4a5da

Provenance: helper lemma. Degree-bounded structural consequence for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46089 and 46102.

In a connected six-vertex-path-free graph with an induced six-cycle, three cops on sites 3, 4, 5 capture a robber outside and nonadjacent to the cycle if every neighbor of the robber touches the cycle and the robber has degree at most eight.
-/

theorem pk_free_six_hole_singleton_deep_robber_degree_at_most_eight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r ≤ 8) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  by_contra lose
  exact lose (pk_free_six_hole_singleton_deep_robber_of_antipodal_or_alternating_exits G hc hp f r far
    (pk_free_six_hole_degree_eight_loss_all_exits_pure_or_alternating G hc hp f r far single deg lose))

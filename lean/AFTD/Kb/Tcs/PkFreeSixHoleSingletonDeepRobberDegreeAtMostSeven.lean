import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfSiteMeetingNonantipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberDegreeAtMostSix
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberDegreeAtMostEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_singleton_deep_robber_degree_at_most_seven

Topic: graphs   Node: 76e95aa310f3

Provenance: helper lemma. OP-606, arXiv:2610.36290. Experiments 45814 and 45885–45890.

Three cops on consecutive sites of an induced six-cycle capture a singleton far robber of degree at most seven in any finite connected graph without an induced six-vertex path.
-/

theorem pk_free_six_hole_singleton_deep_robber_degree_at_most_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r ≤ 7) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  exact pk_free_six_hole_singleton_deep_robber_degree_at_most_eight G hc hp f r far single (by omega)

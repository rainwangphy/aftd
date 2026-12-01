import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossEveryExitMissesEachPureType
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_loss_degree_eight_forces_two_pure_exits

Topic: graphs   Node: b56e169272aa

Provenance: helper lemma. step towards pk_free_six_hole_singleton_deep_robber_degree_at_most_eight

Under a losing configuration, for each antipodal pair there are two distinct nonadjacent neighbours of the robber whose entire cycle neighbourhood is exactly that pair.
-/

/-- Existence plus the every-exit-misses lemma combine to give two nonadjacent pure exits per type, with no degree counting needed. -/
theorem pk_free_six_hole_loss_degree_eight_forces_two_pure_exits {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r ≤ 8)
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (a : Fin 3) :
    ∃ p q : V, G.Adj r p ∧ G.Adj r q ∧ p ≠ q ∧ ¬G.Adj p q ∧
      Op606Pure.signature f a p ∧ Op606Pure.signature f a q := by
  obtain ⟨p,rp,sp⟩ := pk_free_six_hole_singleton_loss_requires_every_antipodal_exit G hc hp f r far single lose a
  obtain ⟨q,qp,pq,rq,sq⟩ := pk_free_six_hole_singleton_loss_every_exit_misses_each_pure_type G hc hp f r far single lose a p rp
  exact ⟨p,q,rp,rq,qp.symm,pq,sp,sq⟩

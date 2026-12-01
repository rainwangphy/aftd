import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfSiteMeetingNonantipodalExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_degree_eight_exits_pure_or_hitting_a_site_wins

Topic: graphs   Node: fe32127ff847

Provenance: helper lemma. step towards pk_free_six_hole_singleton_deep_robber_degree_at_most_eight

If every exit is either pure or adjacent to a fixed cycle vertex f j, then three consecutive cycle cops win (site-meeting after rotating f j to site 0).
-/

/-- Rotation + site-meeting capture; handles the common-contact case (covers zero or one nonpure exit, or several sharing a contact). -/
theorem pk_free_six_hole_degree_eight_exits_pure_or_hitting_a_site_wins {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (j : Fin 6)
    (h : ∀ z, G.Adj r z → (∃ a : Fin 3, Op606Pure.signature f a z) ∨ G.Adj z (f j)) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  by_contra lose
  let g := Op606Rotation.turn f j
  apply Op606GateCount.turn_loses G (by decide) hp f r far single lose j
  apply pk_free_six_hole_singleton_deep_robber_of_site_meeting_nonantipodal_exits G hc hp g r (fun i => far (i+j))
  intro z rz n0
  have miss : ¬G.Adj z (f j) := by
    change ¬G.Adj z (f (0+j)) at n0
    simpa only [zero_add] using n0
  obtain ⟨a,sa⟩ := (h z rz).resolve_right miss
  have different : Op606Pure.grp j ≠ a := fun eq => miss ((sa j).mpr eq)
  have rot : ∀ (j : Fin 6) (a : Fin 3), Op606Pure.grp j ≠ a →
      (∀ i : Fin 6, Op606Pure.grp (i+j)=a ↔ Op606Pure.grp i=1) ∨
      (∀ i : Fin 6, Op606Pure.grp (i+j)=a ↔ Op606Pure.grp i=2) := by decide
  rcases rot j a different with one|two
  · exact Or.inl (fun i => (sa (i+j)).trans (one i))
  · exact Or.inr (fun i => (sa (i+j)).trans (two i))

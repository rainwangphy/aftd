import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixLossNeighborMissingConsecutiveSitesIsPure
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_degree_eight_disjoint_nonpure_exit_wins

Topic: graphs   Node: 76da3f1a0970

Provenance: helper lemma. step towards pk_free_six_hole_singleton_deep_robber_degree_at_most_eight

In a six-vertex-path-free graph with an induced six-cycle and a far robber, suppose two neighbours y, y' of the robber touch the cycle in disjoint sets of sites, neither is a pure antipodal pair, y is not an alternating triple, and all other neighbours are pure antipodal pairs. Then three consecutive cycle cops win.
-/

namespace Op606Harvest

theorem consecutive {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) {z : V} (rz : G.Adj r z)
    (np : ¬∃ a : Fin 3, Op606Pure.signature f a z) (s : Fin 6) : G.Adj z (f s) ∨ G.Adj z (f (1+s)) := by
  by_contra! absent
  let g := Op606Rotation.turn f s
  have single' x (hx : G.Adj r x) : ∃ i, G.Adj x (g i) := by
    obtain ⟨j,hj⟩ := single x hx
    refine ⟨j-s,?_⟩
    change G.Adj x (f (j-s+s))
    simpa only [sub_add_cancel] using hj
  have sig := pk_free_six_loss_neighbor_missing_consecutive_sites_is_pure G hc hp g r z
    (fun i => far (i+s)) single' (Op606GateCount.turn_loses G (by decide) hp f r far single lose s)
    rz (by change ¬G.Adj z (f (0+s)); simpa only [zero_add] using absent.1) absent.2
  have rot : ∀ (s i : Fin 6), (36:Nat).testBit (i-s).val=true ↔
      Op606Pure.grp i = Op606Pure.grp (2+s) := by decide
  apply np
  refine ⟨Op606Pure.grp (2+s), fun i => ?_⟩
  have hi := (sig (i-s)).trans (rot s i)
  change G.Adj z (f (i-s+s)) ↔ _ at hi
  simpa only [sub_add_cancel] using hi

theorem parity {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : SimpleGraph.cycleGraph 6 ↪g G)
    (y z : V) (coverY : ∀ i : Fin 6, G.Adj y (f i) ∨ G.Adj y (f (1+i)))
    (coverZ : ∀ i : Fin 6, G.Adj z (f i) ∨ G.Adj z (f (1+i)))
    (disj : ∀ i : Fin 6, ¬(G.Adj y (f i) ∧ G.Adj z (f i))) :
    ∃ e : Fin 2, ∀ i : Fin 6, G.Adj y (f i) ↔ i.val%2=e.val := by
  let b (i : Fin 6) := decide (G.Adj y (f i))
  have alt (i : Fin 6) : b i ≠ b (1+i) := by
    by_cases left : G.Adj y (f i)
    · have right : ¬ G.Adj y (f (1+i)) := by
        intro right
        rcases coverZ i with hz|hz
        · exact disj i ⟨left,hz⟩
        · exact disj (1+i) ⟨right,hz⟩
      simp [b,left,right]
    · have right := (coverY i).resolve_left left
      simp [b,left,right]
  have classify : ∀ m : Fin 6 → Bool, (∀ i, m i ≠ m (1+i)) →
      ∃ e : Fin 2, ∀ i : Fin 6, m i=true ↔ i.val%2=e.val := by decide
  simpa only [b,decide_eq_true_eq] using classify b alt

end Op606Harvest

/-- The genuine open crux of the degree-8 case: two disjoint nonpure exits cannot both survive when one is a non-alternating triple. -/
theorem pk_free_six_hole_degree_eight_disjoint_nonpure_exit_wins {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r y y' : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (ry : G.Adj r y) (ry' : G.Adj r y')
    (ny : ¬∃ a : Fin 3, Op606Pure.signature f a y)
    (ny' : ¬∃ a : Fin 3, Op606Pure.signature f a y')
    (disj : ∀ i : Fin 6, ¬(G.Adj y (f i) ∧ G.Adj y' (f i)))
    (nya : ¬∃ e : Fin 2, ∀ i : Fin 6, G.Adj y (f i) ↔ i.val % 2 = e.val)
    (others : ∀ w, G.Adj r w → w ≠ y → w ≠ y' → ∃ a : Fin 3, Op606Pure.signature f a w) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  by_contra lose
  apply nya
  exact Op606Harvest.parity G f y y' (Op606Harvest.consecutive G hc hp f r far single lose ry ny)
    (Op606Harvest.consecutive G hc hp f r far single lose ry' ny') disj

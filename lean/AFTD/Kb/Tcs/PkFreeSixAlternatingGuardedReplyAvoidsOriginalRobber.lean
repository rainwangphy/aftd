import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixLossNeighborMissingConsecutiveSitesIsPure
import AFTD.Kb.Tcs.PkFreeSixAlternatingFarGateAvoidsPureGuard
import AFTD.Kb.Tcs.PkFreeSixAlternatingGateAvoidsPureUnderGuard
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_six_alternating_guarded_reply_avoids_original_robber

Topic: graphs   Node: 4bcbcf10d5ad

Provenance: helper lemma. A guarded-reply branch of the six-cycle universal-gate pursuit for OP-606.

Under the original loss hypothesis, suppose three independent pure guards and an alternating-contact vertex all avoid a cycle-universal gate. Any neighbor of the alternating vertex avoiding the universal gate and consecutive cycle sites 0 and 1 must avoid the original robber.
-/

theorem pk_free_six_alternating_guarded_reply_avoids_original_robber {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y a w : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ x, G.Adj r x → ∃ i, G.Adj x (f i)) (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18) (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 63) (sa : Op606Force.sign f a 21) (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2) (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) (nya : ¬G.Adj y a) (aw : G.Adj a w) (nyw : ¬G.Adj y w) (nw0 : ¬G.Adj w (f 0)) (nw1 : ¬G.Adj w (f 1)) : ¬G.Adj r w := by
  intro rw
  have sw := pk_free_six_loss_neighbor_missing_consecutive_sites_is_pure G hc hp f r w far single lose rw nw0 nw1
  have rotated (z : V) (m n : Nat) (h : Op606Force.sign f z m)
      (table : ∀ i : Fin 6, m.testBit (i+4).val=n.testBit i.val) :
      Op606Force.sign (Op606Rotation.turn f 4) z n := by
    intro i
    change G.Adj z (f (i+4)) ↔ n.testBit i.val=true
    rw [h (i+4), table i]
  have sp : Op606Force.sign (Op606Rotation.turn f 4) p1 9 :=
    rotated p1 18 9 s1 (by intro i; fin_cases i <;> decide)
  have ss : Op606Force.sign (Op606Rotation.turn f 4) p0 36 :=
    rotated p0 9 36 s0 (by intro i; fin_cases i <;> decide)
  have sy' : Op606Force.sign (Op606Rotation.turn f 4) y 63 :=
    rotated y 63 63 sy (by intro i; fin_cases i <;> decide)
  have sa' : Op606Force.sign (Op606Rotation.turn f 4) a 21 :=
    rotated a 21 21 sa (by intro i; fin_cases i <;> decide)
  have nap0 : ¬G.Adj a p0 :=
    pk_free_six_alternating_far_gate_avoids_pure_guard G hp (Op606Rotation.turn f 4)
      p1 p0 y a sp ss sy' sa' (fun h => ny1 h.symm) (fun h => ny0 h.symm)
      (fun h => nya h.symm) (fun h => n01 h.symm)
  exact (pk_free_six_alternating_gate_avoids_pure_under_guard G hp f p0 w y a
    s0 sw sy sa (fun h => ny0 h.symm) (fun h => nyw h.symm) (fun h => nya h.symm)
    (fun h => nap0 h.symm)) aw

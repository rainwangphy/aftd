import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixAlternatingFarGateAvoidsPureGuard
import AFTD.Kb.Tcs.PkFreeSixAlternatingGateAvoidsPureUnderGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# pk_free_six_alternating_guarded_reply_cycle_profile

Topic: graphs   Node: 05d71aacf6a7

Provenance: helper lemma. The alternating far-component branch of the universal-gate pursuit in OP-606.

For three independent pure gates and an alternating vertex all avoiding a cycle-universal gate, a neighbor of the alternating vertex that also avoids the universal gate and cycle sites 0 and 1 has cycle-contact mask 0, 56, or 60, provided the original far robber has the singleton condition.
-/

theorem pk_free_six_alternating_guarded_reply_cycle_profile {V : Type*} (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y a w : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ x, G.Adj r x → ∃ i, G.Adj x (f i)) (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18) (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 63) (sa : Op606Force.sign f a 21) (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y) (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2) (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) (nya : ¬G.Adj y a) (aw : G.Adj a w) (nyw : ¬G.Adj y w) (nw0 : ¬G.Adj w (f 0)) (nw1 : ¬G.Adj w (f 1)) : Op606Force.sign f w 0 ∨ Op606Force.sign f w 56 ∨ Op606Force.sign f w 60 := by
  classical
  have ban0 (h9_11 : ¬G.Adj p2 a) (h6_11 : ¬G.Adj r a) (h8_11 : ¬G.Adj p1 a) : False := by
    exact Op606Pure.path6 G hp (f 0) a (f 2) p2 r p1
      (((sa 0).mpr (by decide : (21:Nat).testBit (0:Fin 6).val=true))).symm
      ((((sa 2).mpr (by decide : (21:Nat).testBit (2:Fin 6).val=true))).symm).symm
      (((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm
      (rp2).symm
      rp1
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => ((far 0).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (h9_11) e.symm)
      (fun e => (h6_11) e.symm)
      (fun e => (h8_11) e.symm)
      (fun e => ((far 2).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (2:Fin 6).val=true)) ((s1 2).mp e))) e.symm)
      (fun e => (n12) e.symm)
  have ban1 (h3_12 : G.Adj (f 3) w) (h8_12 : ¬G.Adj p1 w) (h4_12 : ¬G.Adj (f 4) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) p1 (f 4) (f 3) w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      ((((s1 4).mpr (by decide : (18:Nat).testBit (4:Fin 6).val=true))).symm).symm
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))).symm
      h3_12
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)) e.symm)
      h8_12
      h4_12
  have ban2 (h3_12 : G.Adj (f 3) w) (h5_12 : ¬G.Adj (f 5) w) (h9_12 : ¬G.Adj p2 w) (h2_12 : ¬G.Adj (f 2) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 5) p2 (f 2) (f 3) w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      (((s2 5).mpr (by decide : (36:Nat).testBit (5:Fin 6).val=true))).symm
      ((((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm).symm
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
      h3_12
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))) e.symm)
      h5_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((s2 3).mp e))) e.symm)) e.symm)
      h9_12
      h2_12
  have ban3 (h4_12 : G.Adj (f 4) w) (h7_12 : ¬G.Adj p0 w) (h6_12 : ¬G.Adj r w) (h8_12 : ¬G.Adj p1 w) : False := by
    exact Op606Pure.path6 G hp (f 0) p0 r p1 (f 4) w
      (((s0 0).mpr (by decide : (9:Nat).testBit (0:Fin 6).val=true))).symm
      (rp0).symm
      rp1
      ((((s1 4).mpr (by decide : (18:Nat).testBit (4:Fin 6).val=true))).symm).symm
      h4_12
      (fun e => ((far 0).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      n01
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (4:Fin 6).val=true)) ((s0 4).mp e))) e.symm)) e.symm)
      h7_12
      (fun e => ((fun e => ((far 4).2) e.symm)) e.symm)
      h6_12
      h8_12
  have ban4 (h2_12 : G.Adj (f 2) w) (h5_12 : ¬G.Adj (f 5) w) (h4_12 : ¬G.Adj (f 4) w) (h3_12 : ¬G.Adj (f 3) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) (f 2) w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5))).symm
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))).symm
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))).symm
      h2_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e))) e.symm)
      h5_12
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e))) e.symm)
      h4_12
      h3_12
  have ban5 (h8_12 : G.Adj p1 w) (h2_12 : G.Adj (f 2) w) (h5_12 : ¬G.Adj (f 5) w) (h4_12 : ¬G.Adj (f 4) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) p1 w (f 2)
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5))).symm
      (((s1 4).mpr (by decide : (18:Nat).testBit (4:Fin 6).val=true))).symm
      h8_12
      (h2_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (5:Fin 6).val=true)) ((s1 5).mp e))) e.symm)
      h5_12
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e))) e.symm)
      h4_12
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (2:Fin 6).val=true)) ((s1 2).mp e))) e.symm)) e.symm)
  have ban6 (h8_12 : G.Adj p1 w) (h2_12 : G.Adj (f 2) w) (h7_12 : ¬G.Adj p0 w) (h6_12 : ¬G.Adj r w) : False := by
    exact Op606Pure.path6 G hp (f 0) p0 r p1 w (f 2)
      (((s0 0).mpr (by decide : (9:Nat).testBit (0:Fin 6).val=true))).symm
      (rp0).symm
      rp1
      h8_12
      (h2_12).symm
      (fun e => ((far 0).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      n01
      h7_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (2:Fin 6).val=true)) ((s0 2).mp e))) e.symm)) e.symm)
      h6_12
      (fun e => ((fun e => ((far 2).2) e.symm)) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (2:Fin 6).val=true)) ((s1 2).mp e))) e.symm)) e.symm)
  have ban7 (h8_12 : G.Adj p1 w) (h7_12 : ¬G.Adj p0 w) (h4_12 : ¬G.Adj (f 4) w) : False := by
    exact Op606Pure.path6 G hp p0 (f 0) y (f 4) p1 w
      ((((s0 0).mpr (by decide : (9:Nat).testBit (0:Fin 6).val=true))).symm).symm
      (((sy 0).mpr (by decide : (63:Nat).testBit (0:Fin 6).val=true))).symm
      ((((sy 4).mpr (by decide : (63:Nat).testBit (4:Fin 6).val=true))).symm).symm
      (((s1 4).mpr (by decide : (18:Nat).testBit (4:Fin 6).val=true))).symm
      h8_12
      (fun e => (ny0) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (4:Fin 6).val=true)) ((s0 4).mp e))) e.symm)) e.symm)
      n01
      h7_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => ((fun e => (ny1) e.symm)) e.symm)
      nyw
      h4_12
  have ban8 (h5_12 : G.Adj (f 5) w) (h2_12 : ¬G.Adj (f 2) w) (h3_12 : ¬G.Adj (f 3) w) (h4_12 : ¬G.Adj (f 4) w) : False := by
    exact Op606Pure.path6 G hp (f 1) (f 2) (f 3) (f 4) (f 5) w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5))
      h5_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e))
      h2_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))
      h3_12
      h4_12
  have ban9 (h2_12 : G.Adj (f 2) w) (h7_12 : ¬G.Adj p0 w) (h6_12 : ¬G.Adj r w) (h9_12 : ¬G.Adj p2 w) : False := by
    exact Op606Pure.path6 G hp (f 0) p0 r p2 (f 2) w
      (((s0 0).mpr (by decide : (9:Nat).testBit (0:Fin 6).val=true))).symm
      (rp0).symm
      rp2
      ((((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm).symm
      h2_12
      (fun e => ((far 0).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      n02
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (2:Fin 6).val=true)) ((s0 2).mp e))) e.symm)) e.symm)
      h7_12
      (fun e => ((fun e => ((far 2).2) e.symm)) e.symm)
      h6_12
      h9_12
  have ban10 (h9_12 : G.Adj p2 w) (h8_12 : ¬G.Adj p1 w) (h6_12 : ¬G.Adj r w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) p1 r p2 w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      (rp1).symm
      rp2
      h9_12
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => ((far 0).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => ((far 1).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((s2 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      n12
      h8_12
      h6_12
  have ban11 (h5_12 : G.Adj (f 5) w) (h7_12 : ¬G.Adj p0 w) (h7_11 : ¬G.Adj p0 a) (h3_12 : ¬G.Adj (f 3) w) : False := by
    exact Op606Pure.path6 G hp p0 (f 3) y (f 5) w a
      ((((s0 3).mpr (by decide : (9:Nat).testBit (3:Fin 6).val=true))).symm).symm
      (((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm
      ((((sy 5).mpr (by decide : (63:Nat).testBit (5:Fin 6).val=true))).symm).symm
      h5_12
      (aw).symm
      (fun e => (ny0) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((s0 5).mp e))) e.symm)) e.symm)
      h7_12
      h7_11
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))
      h3_12
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      nyw
      nya
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (5:Fin 6).val=true)) ((sa 5).mp e))) e.symm)
  have ban12 (h7_11 : G.Adj p0 a) (h3_12 : ¬G.Adj (f 3) w) (h7_12 : ¬G.Adj p0 w) : False := by
    exact Op606Pure.path6 G hp (f 1) y (f 3) p0 a w
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      ((((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm).symm
      (((s0 3).mpr (by decide : (9:Nat).testBit (3:Fin 6).val=true))).symm
      h7_11
      aw
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      nya
      nyw
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      h3_12
      h7_12
  have ban13 (h4_12 : G.Adj (f 4) w) (h6_12 : G.Adj r w) (h5_12 : ¬G.Adj (f 5) w) : False := by
    exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) (f 4) w r
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))).symm
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5))).symm
      h4_12
      (h6_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => ((far 1).2) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => ((far 0).2) e.symm)
      h5_12
      (fun e => ((far 5).2) e.symm)
      (fun e => ((far 4).2) e.symm)
  have ban14 (h6_12 : G.Adj r w) (h3_12 : G.Adj (f 3) w) (h8_12 : ¬G.Adj p1 w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) p1 r w (f 3)
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      (rp1).symm
      h6_12
      (h3_12).symm
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => ((far 0).2) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => ((far 1).2) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      h8_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)) e.symm)
      (fun e => ((fun e => ((far 3).2) e.symm)) e.symm)
  have ban15 (h3_12 : G.Adj (f 3) w) (h6_12 : G.Adj r w) (h2_12 : ¬G.Adj (f 2) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) w r
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
      h3_12
      (h6_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => ((far 0).2) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => ((far 1).2) e.symm)
      h2_12
      (fun e => ((far 2).2) e.symm)
      (fun e => ((far 3).2) e.symm)
  have ban16 (h6_12 : G.Adj r w) (h4_12 : G.Adj (f 4) w) (h7_12 : ¬G.Adj p0 w) : False := by
    exact Op606Pure.path6 G hp (f 1) (f 0) p0 r w (f 4)
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))).symm
      (((s0 0).mpr (by decide : (9:Nat).testBit (0:Fin 6).val=true))).symm
      (rp0).symm
      h6_12
      (h4_12).symm
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => ((far 1).2) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => ((far 0).2) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      h7_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (4:Fin 6).val=true)) ((s0 4).mp e))) e.symm)) e.symm)
      (fun e => ((fun e => ((far 4).2) e.symm)) e.symm)
  have ban17 (h9_12 : G.Adj p2 w) (h4_12 : G.Adj (f 4) w) (h2_12 : ¬G.Adj (f 2) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) p2 w (f 4)
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
      (((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm
      h9_12
      (h4_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((s2 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      h2_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e))
      (fun e => ((fun e => ((fun e => (by decide : ¬((36:Nat).testBit (4:Fin 6).val=true)) ((s2 4).mp e))) e.symm)) e.symm)
  have ban18 (h4_12 : G.Adj (f 4) w) (h2_12 : ¬G.Adj (f 2) w) (h3_12 : ¬G.Adj (f 3) w) : False := by
    exact Op606Pure.path6 G hp (f 0) (f 1) (f 2) (f 3) (f 4) w
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))
      h4_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e))
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e))
      h2_12
      h3_12
  have ban19 (h7_12 : G.Adj p0 w) (h8_12 : ¬G.Adj p1 w) (h4_12 : ¬G.Adj (f 4) w) (h3_12 : ¬G.Adj (f 3) w) : False := by
    exact Op606Pure.path6 G hp (f 1) p1 (f 4) (f 3) p0 w
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      ((((s1 4).mpr (by decide : (18:Nat).testBit (4:Fin 6).val=true))).symm).symm
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4))).symm
      (((s0 3).mpr (by decide : (9:Nat).testBit (3:Fin 6).val=true))).symm
      h7_12
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)) e.symm)
      (fun e => (n01) e.symm)
      h8_12
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (4:Fin 6).val=true)) ((s0 4).mp e))) e.symm)
      h4_12
      h3_12
  have ban20 (h7_12 : G.Adj p0 w) (h3_12 : ¬G.Adj (f 3) w) (h7_11 : ¬G.Adj p0 a) : False := by
    exact Op606Pure.path6 G hp (f 1) y (f 3) p0 w a
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      ((((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm).symm
      (((s0 3).mpr (by decide : (9:Nat).testBit (3:Fin 6).val=true))).symm
      h7_12
      (aw).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      nyw
      nya
      h3_12
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      h7_11
  have ban21 (h8_12 : G.Adj p1 w) (h3_12 : ¬G.Adj (f 3) w) (h8_11 : ¬G.Adj p1 a) : False := by
    exact Op606Pure.path6 G hp (f 3) y (f 0) a w p1
      (((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm
      ((((sy 0).mpr (by decide : (63:Nat).testBit (0:Fin 6).val=true))).symm).symm
      (((sa 0).mpr (by decide : (21:Nat).testBit (0:Fin 6).val=true))).symm
      aw
      (h8_12).symm
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      h3_12
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)
      nya
      nyw
      (fun e => ((fun e => (ny1) e.symm)) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => (h8_11) e.symm)
  have ban22 (h8_11 : G.Adj p1 a) (h7_11 : G.Adj p0 a) : False := by
    exact Op606Pure.path6 G hp (f 5) y (f 1) p1 a p0
      (((sy 5).mpr (by decide : (63:Nat).testBit (5:Fin 6).val=true))).symm
      ((((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm).symm
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      h8_11
      (h7_11).symm
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (5:Fin 6).val=true)) ((s1 5).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (5:Fin 6).val=true)) ((sa 5).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((s0 5).mp e))) e.symm)
      (fun e => ((fun e => (ny1) e.symm)) e.symm)
      nya
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (n01) e.symm)
  have ban23 (h7_11 : G.Adj p0 a) (h8_11 : ¬G.Adj p1 a) : False := by
    exact Op606Pure.path6 G hp p1 (f 1) y (f 3) p0 a
      ((((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm).symm
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      ((((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm).symm
      (((s0 3).mpr (by decide : (9:Nat).testBit (3:Fin 6).val=true))).symm
      h7_11
      (fun e => (ny1) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)) e.symm)
      (fun e => (n01) e.symm)
      h8_11
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      nya
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
  have ban24 (h9_12 : G.Adj p2 w) (h8_12 : G.Adj p1 w) (h2_12 : ¬G.Adj (f 2) w) : False := by
    exact Op606Pure.path6 G hp (f 0) y (f 2) p2 w p1
      (((sy 0).mpr (by decide : (63:Nat).testBit (0:Fin 6).val=true))).symm
      ((((sy 2).mpr (by decide : (63:Nat).testBit (2:Fin 6).val=true))).symm).symm
      (((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm
      h9_12
      (h8_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (0:Fin 6).val=true)) ((s1 0).mp e))) e.symm)
      (fun e => ((fun e => (ny2) e.symm)) e.symm)
      nyw
      (fun e => ((fun e => (ny1) e.symm)) e.symm)
      h2_12
      (fun e => ((fun e => (by decide : ¬((18:Nat).testBit (2:Fin 6).val=true)) ((s1 2).mp e))) e.symm)
      (fun e => (n12) e.symm)
  have ban25 (h5_12 : G.Adj (f 5) w) (h7_12 : G.Adj p0 w) (h2_12 : ¬G.Adj (f 2) w) (h9_12 : ¬G.Adj p2 w) : False := by
    exact Op606Pure.path6 G hp (f 1) (f 2) p2 (f 5) w p0
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2))
      (((s2 2).mpr (by decide : (36:Nat).testBit (2:Fin 6).val=true))).symm
      ((((s2 5).mpr (by decide : (36:Nat).testBit (5:Fin 6).val=true))).symm).symm
      h5_12
      (h7_12).symm
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((s2 1).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e))
      h2_12
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (2:Fin 6).val=true)) ((s0 2).mp e))) e.symm)
      h9_12
      (fun e => (n02) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((s0 5).mp e))) e.symm)
  have ban26 (h6_11 : G.Adj r a) (h3_12 : G.Adj (f 3) w) (h8_11 : ¬G.Adj p1 a) (h8_12 : ¬G.Adj p1 w) (h6_12 : ¬G.Adj r w) : False := by
    exact Op606Pure.path6 G hp (f 1) p1 r a w (f 3)
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      (rp1).symm
      h6_11
      aw
      (h3_12).symm
      (fun e => ((far 1).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      h8_11
      h8_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (3:Fin 6).val=true)) ((s1 3).mp e))) e.symm)) e.symm)
      h6_12
      (fun e => ((fun e => ((far 3).2) e.symm)) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)) e.symm)
  have ban27 (h7_12 : G.Adj p0 w) (h8_12 : ¬G.Adj p1 w) (h8_11 : ¬G.Adj p1 a) (h6_12 : ¬G.Adj r w) (h6_11 : ¬G.Adj r a) (h7_11 : ¬G.Adj p0 a) : False := by
    exact Op606Pure.path6 G hp (f 1) p1 r p0 w a
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      (rp1).symm
      rp0
      h7_12
      (aw).symm
      (fun e => ((far 1).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => (n01) e.symm)
      h8_12
      h8_11
      h6_12
      h6_11
      h7_11
  have ban28 (h7_12 : G.Adj p0 w) (h6_12 : ¬G.Adj r w) (h6_11 : ¬G.Adj r a) (h7_11 : ¬G.Adj p0 a) : False := by
    exact Op606Pure.path6 G hp (f 1) y r p0 w a
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      (ry).symm
      rp0
      h7_12
      (aw).symm
      (fun e => ((far 1).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      nyw
      nya
      h6_12
      h6_11
      h7_11
  have ban29 (h3_12 : G.Adj (f 3) w) (h5_12 : ¬G.Adj (f 5) w) (h9_12 : ¬G.Adj p2 w) (h9_11 : ¬G.Adj p2 a) : False := by
    exact Op606Pure.path6 G hp (f 3) w a (f 0) (f 5) p2
      h3_12
      (aw).symm
      ((((sa 0).mpr (by decide : (21:Nat).testBit (0:Fin 6).val=true))).symm).symm
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      (((s2 5).mpr (by decide : (36:Nat).testBit (5:Fin 6).val=true))).symm
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((s2 3).mp e))) e.symm)
      (fun e => ((fun e => (nw0) e.symm)) e.symm)
      (fun e => (h5_12) e.symm)
      (fun e => (h9_12) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((21:Nat).testBit (5:Fin 6).val=true)) ((sa 5).mp e))) e.symm)) e.symm)
      (fun e => (h9_11) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
  have ban30 (h3_12 : G.Adj (f 3) w) (h9_11 : G.Adj p2 a) (h9_12 : ¬G.Adj p2 w) : False := by
    exact Op606Pure.path6 G hp (f 1) y (f 3) w a p2
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      ((((sy 3).mpr (by decide : (63:Nat).testBit (3:Fin 6).val=true))).symm).symm
      h3_12
      (aw).symm
      (h9_11).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((s2 1).mp e))) e.symm)
      nyw
      nya
      (fun e => ((fun e => (ny2) e.symm)) e.symm)
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp e))) e.symm)
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((s2 3).mp e))) e.symm)
      (fun e => (h9_12) e.symm)
  have ban31 (h7_12 : G.Adj p0 w) (h5_12 : G.Adj (f 5) w) (h8_12 : ¬G.Adj p1 w) (h6_12 : ¬G.Adj r w) : False := by
    exact Op606Pure.path6 G hp (f 1) p1 r p0 w (f 5)
      (((s1 1).mpr (by decide : (18:Nat).testBit (1:Fin 6).val=true))).symm
      (rp1).symm
      rp0
      h7_12
      (h5_12).symm
      (fun e => ((far 1).2) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))
      (fun e => (n01) e.symm)
      h8_12
      (fun e => ((fun e => ((fun e => (by decide : ¬((18:Nat).testBit (5:Fin 6).val=true)) ((s1 5).mp e))) e.symm)) e.symm)
      h6_12
      (fun e => ((fun e => ((far 5).2) e.symm)) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((s0 5).mp e))) e.symm)) e.symm)
  have ban32 (h9_12 : G.Adj p2 w) (h3_12 : G.Adj (f 3) w) (h5_12 : ¬G.Adj (f 5) w) : False := by
    exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) p2 w (f 3)
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1))).symm
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      (((s2 5).mpr (by decide : (36:Nat).testBit (5:Fin 6).val=true))).symm
      h9_12
      (h3_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((s2 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((36:Nat).testBit (0:Fin 6).val=true)) ((s2 0).mp e))) e.symm)
      (fun e => (nw0) e.symm)
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e))
      h5_12
      (fun e => ((fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e))) e.symm)
      (fun e => ((fun e => ((fun e => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((s2 3).mp e))) e.symm)) e.symm)
  have ban33 (h7_12 : G.Adj p0 w) (h4_12 : ¬G.Adj (f 4) w) (h7_11 : ¬G.Adj p0 a) : False := by
    exact Op606Pure.path6 G hp (f 1) y (f 4) a w p0
      (((sy 1).mpr (by decide : (63:Nat).testBit (1:Fin 6).val=true))).symm
      ((((sy 4).mpr (by decide : (63:Nat).testBit (4:Fin 6).val=true))).symm).symm
      (((sa 4).mpr (by decide : (21:Nat).testBit (4:Fin 6).val=true))).symm
      aw
      (h7_12).symm
      (fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e))
      (fun e => ((fun e => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp e))) e.symm)
      (fun e => (nw1) e.symm)
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((s0 1).mp e))) e.symm)
      nya
      nyw
      (fun e => ((fun e => (ny0) e.symm)) e.symm)
      h4_12
      (fun e => ((fun e => (by decide : ¬((9:Nat).testBit (4:Fin 6).val=true)) ((s0 4).mp e))) e.symm)
      (fun e => (h7_11) e.symm)
  have prof0 (h2_12 : ¬G.Adj (f 2) w) (h3_12 : ¬G.Adj (f 3) w) (h4_12 : ¬G.Adj (f 4) w) (h5_12 : ¬G.Adj (f 5) w) : Op606Force.sign f w 0 := by
    intro i
    fin_cases i
    · exact iff_of_false nw0 (by decide)
    · exact iff_of_false nw1 (by decide)
    · exact iff_of_false (fun e => (h2_12) e.symm) (by decide)
    · exact iff_of_false (fun e => (h3_12) e.symm) (by decide)
    · exact iff_of_false (fun e => (h4_12) e.symm) (by decide)
    · exact iff_of_false (fun e => (h5_12) e.symm) (by decide)
  have prof56 (h2_12 : ¬G.Adj (f 2) w) (h3_12 : G.Adj (f 3) w) (h4_12 : G.Adj (f 4) w) (h5_12 : G.Adj (f 5) w) : Op606Force.sign f w 56 := by
    intro i
    fin_cases i
    · exact iff_of_false nw0 (by decide)
    · exact iff_of_false nw1 (by decide)
    · exact iff_of_false (fun e => (h2_12) e.symm) (by decide)
    · exact iff_of_true (h3_12).symm (by decide)
    · exact iff_of_true (h4_12).symm (by decide)
    · exact iff_of_true (h5_12).symm (by decide)
  have prof60 (h2_12 : G.Adj (f 2) w) (h3_12 : G.Adj (f 3) w) (h4_12 : G.Adj (f 4) w) (h5_12 : G.Adj (f 5) w) : Op606Force.sign f w 60 := by
    intro i
    fin_cases i
    · exact iff_of_false nw0 (by decide)
    · exact iff_of_false nw1 (by decide)
    · exact iff_of_true (h2_12).symm (by decide)
    · exact iff_of_true (h3_12).symm (by decide)
    · exact iff_of_true (h4_12).symm (by decide)
    · exact iff_of_true (h5_12).symm (by decide)
  by_cases h3_12 : G.Adj (f 3) w
  · by_cases h9_12 : G.Adj p2 w
    · by_cases h6_12 : G.Adj r w
      · by_cases h4_12 : G.Adj (f 4) w
        · by_cases h5_12 : G.Adj (f 5) w
          · by_cases h2_12 : G.Adj (f 2) w
            · exact Or.inr (Or.inr (prof60 h2_12 h3_12 h4_12 h5_12))
            · exact False.elim (ban15 h3_12 h6_12 h2_12)
          · exact False.elim (ban13 h4_12 h6_12 h5_12)
        · by_cases h8_12 : G.Adj p1 w
          · by_cases h2_12 : G.Adj (f 2) w
            · by_cases h7_11 : G.Adj p0 a
              · by_cases h8_11 : G.Adj p1 a
                · exact False.elim (ban22 h8_11 h7_11)
                · exact False.elim (ban23 h7_11 h8_11)
              · by_cases h7_12 : G.Adj p0 w
                · exact False.elim (ban33 h7_12 h4_12 h7_11)
                · exact False.elim (ban7 h8_12 h7_12 h4_12)
            · exact False.elim (ban15 h3_12 h6_12 h2_12)
          · exact False.elim (ban1 h3_12 h8_12 h4_12)
      · by_cases h8_12 : G.Adj p1 w
        · by_cases h2_12 : G.Adj (f 2) w
          · by_cases h5_12 : G.Adj (f 5) w
            · by_cases h4_12 : G.Adj (f 4) w
              · exact Or.inr (Or.inr (prof60 h2_12 h3_12 h4_12 h5_12))
              · by_cases h7_12 : G.Adj p0 w
                · by_cases h7_11 : G.Adj p0 a
                  · by_cases h8_11 : G.Adj p1 a
                    · exact False.elim (ban22 h8_11 h7_11)
                    · exact False.elim (ban23 h7_11 h8_11)
                  · exact False.elim (ban33 h7_12 h4_12 h7_11)
                · exact False.elim (ban6 h8_12 h2_12 h7_12 h6_12)
            · exact False.elim (ban32 h9_12 h3_12 h5_12)
          · exact False.elim (ban24 h9_12 h8_12 h2_12)
        · exact False.elim (ban10 h9_12 h8_12 h6_12)
    · by_cases h4_12 : G.Adj (f 4) w
      · by_cases h5_12 : G.Adj (f 5) w
        · by_cases h2_12 : G.Adj (f 2) w
          · exact Or.inr (Or.inr (prof60 h2_12 h3_12 h4_12 h5_12))
          · exact Or.inr (Or.inl (prof56 h2_12 h3_12 h4_12 h5_12))
        · by_cases h6_12 : G.Adj r w
          · exact False.elim (ban13 h4_12 h6_12 h5_12)
          · by_cases h9_11 : G.Adj p2 a
            · exact False.elim (ban30 h3_12 h9_11 h9_12)
            · exact False.elim (ban29 h3_12 h5_12 h9_12 h9_11)
      · by_cases h8_12 : G.Adj p1 w
        · by_cases h2_12 : G.Adj (f 2) w
          · by_cases h9_11 : G.Adj p2 a
            · exact False.elim (ban30 h3_12 h9_11 h9_12)
            · by_cases h7_12 : G.Adj p0 w
              · by_cases h7_11 : G.Adj p0 a
                · by_cases h8_11 : G.Adj p1 a
                  · exact False.elim (ban22 h8_11 h7_11)
                  · exact False.elim (ban23 h7_11 h8_11)
                · exact False.elim (ban33 h7_12 h4_12 h7_11)
              · exact False.elim (ban7 h8_12 h7_12 h4_12)
          · by_cases h7_12 : G.Adj p0 w
            · by_cases h5_12 : G.Adj (f 5) w
              · exact False.elim (ban25 h5_12 h7_12 h2_12 h9_12)
              · exact False.elim (ban2 h3_12 h5_12 h9_12 h2_12)
            · exact False.elim (ban7 h8_12 h7_12 h4_12)
        · exact False.elim (ban1 h3_12 h8_12 h4_12)
  · by_cases h7_12 : G.Adj p0 w
    · by_cases h4_12 : G.Adj (f 4) w
      · by_cases h7_11 : G.Adj p0 a
        · by_cases h8_11 : G.Adj p1 a
          · exact False.elim (ban22 h8_11 h7_11)
          · exact False.elim (ban23 h7_11 h8_11)
        · exact False.elim (ban20 h7_12 h3_12 h7_11)
      · by_cases h7_11 : G.Adj p0 a
        · by_cases h8_11 : G.Adj p1 a
          · exact False.elim (ban22 h8_11 h7_11)
          · exact False.elim (ban23 h7_11 h8_11)
        · exact False.elim (ban20 h7_12 h3_12 h7_11)
    · by_cases h4_12 : G.Adj (f 4) w
      · by_cases h6_12 : G.Adj r w
        · exact False.elim (ban16 h6_12 h4_12 h7_12)
        · by_cases h8_12 : G.Adj p1 w
          · by_cases h2_12 : G.Adj (f 2) w
            · exact False.elim (ban6 h8_12 h2_12 h7_12 h6_12)
            · exact False.elim (ban18 h4_12 h2_12 h3_12)
          · exact False.elim (ban3 h4_12 h7_12 h6_12 h8_12)
      · by_cases h2_12 : G.Adj (f 2) w
        · by_cases h7_11 : G.Adj p0 a
          · exact False.elim (ban12 h7_11 h3_12 h7_12)
          · by_cases h5_12 : G.Adj (f 5) w
            · exact False.elim (ban11 h5_12 h7_12 h7_11 h3_12)
            · exact False.elim (ban4 h2_12 h5_12 h4_12 h3_12)
        · by_cases h5_12 : G.Adj (f 5) w
          · exact False.elim (ban8 h5_12 h2_12 h3_12 h4_12)
          · exact Or.inl (prof0 h2_12 h3_12 h4_12 h5_12)

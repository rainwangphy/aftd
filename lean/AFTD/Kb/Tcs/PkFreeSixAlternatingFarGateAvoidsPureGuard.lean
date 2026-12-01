import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit

/-!
# pk_free_six_alternating_far_gate_avoids_pure_guard

Topic: graphs   Node: 36f18889f40b

Provenance: helper lemma. Local geometry of the six-cycle universal-gate branch of OP-606.

In a graph without an induced six-vertex path, an alternating-contact gate avoiding a cycle-universal gate cannot meet a pure antipodal gate, if a second independent pure gate and the alternating gate also avoid the universal gate.
-/

theorem pk_free_six_alternating_far_gate_avoids_pure_guard {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (p s y a : V) (sp : Op606Force.sign f p 9) (ss : Op606Force.sign f s 36)
    (sy : Op606Force.sign f y 63) (sa : Op606Force.sign f a 21)
    (npy : ¬G.Adj p y) (nsy : ¬G.Adj s y) (nay : ¬G.Adj a y)
    (nps : ¬G.Adj p s) : ¬G.Adj a s := by
  intro edge
  by_cases pa : G.Adj p a
  ·
    exact Op606Pure.path6 G hp (f 1) y (f 3) p a s
      (((sy 1).mpr (by decide : ((63:Nat).testBit (1:Fin 6).val=true))).symm)
      ((sy 3).mpr (by decide : ((63:Nat).testBit (3:Fin 6).val=true)))
      (((sp 3).mpr (by decide : ((9:Nat).testBit (3:Fin 6).val=true))).symm)
      pa
      edge
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h))
      (fun h => (fun h => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((sp 1).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((ss 1).mp h)) h.symm)
      (fun h => npy h.symm)
      (fun h => nay h.symm)
      (fun h => nsy h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((ss 3).mp h)) h.symm)
      nps
  ·
    exact Op606Pure.path6 G hp p (f 3) y (f 5) s a
      ((sp 3).mpr (by decide : ((9:Nat).testBit (3:Fin 6).val=true)))
      (((sy 3).mpr (by decide : ((63:Nat).testBit (3:Fin 6).val=true))).symm)
      ((sy 5).mpr (by decide : ((63:Nat).testBit (5:Fin 6).val=true)))
      (((ss 5).mpr (by decide : ((36:Nat).testBit (5:Fin 6).val=true))).symm)
      (edge.symm)
      npy
      (fun h => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((sp 5).mp h))
      nps
      pa
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((ss 3).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp h)) h.symm)
      (fun h => nsy h.symm)
      (fun h => nay h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (5:Fin 6).val=true)) ((sa 5).mp h)) h.symm)

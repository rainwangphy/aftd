import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits

/-!
# pk_free_six_alternating_gate_avoids_pure_under_guard

Topic: graphs   Node: a959bd6b06d5

Provenance: helper lemma. Local geometry of the six-cycle universal-gate branch of OP-606.

An alternating-contact vertex and a pure gate that both avoid a cycle-universal vertex cannot be adjacent if the alternating vertex also avoids an appropriate pure guard that avoids the universal vertex.
-/

theorem pk_free_six_alternating_gate_avoids_pure_under_guard {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (p s y a : V) (sp : Op606Force.sign f p 9) (ss : Op606Force.sign f s 36)
    (sy : Op606Force.sign f y 63) (sa : Op606Force.sign f a 21)
    (npy : ¬G.Adj p y) (nsy : ¬G.Adj s y) (nay : ¬G.Adj a y)
    (npa : ¬G.Adj p a) : ¬G.Adj a s := by
  intro edge
  by_cases ps : G.Adj p s
  ·
    exact Op606Pure.path6 G hp (f 1) y (f 3) p s a
      (((sy 1).mpr (by decide : ((63:Nat).testBit (1:Fin 6).val=true))).symm)
      ((sy 3).mpr (by decide : ((63:Nat).testBit (3:Fin 6).val=true)))
      (((sp 3).mpr (by decide : ((9:Nat).testBit (3:Fin 6).val=true))).symm)
      ps
      (edge.symm)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h))
      (fun h => (fun h => (by decide : ¬((9:Nat).testBit (1:Fin 6).val=true)) ((sp 1).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (1:Fin 6).val=true)) ((ss 1).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (1:Fin 6).val=true)) ((sa 1).mp h)) h.symm)
      (fun h => npy h.symm)
      (fun h => nsy h.symm)
      (fun h => nay h.symm)
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((ss 3).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp h)) h.symm)
      npa
  ·
    exact Op606Pure.path6 G hp p (f 3) y (f 5) s a
      ((sp 3).mpr (by decide : ((9:Nat).testBit (3:Fin 6).val=true)))
      (((sy 3).mpr (by decide : ((63:Nat).testBit (3:Fin 6).val=true))).symm)
      ((sy 5).mpr (by decide : ((63:Nat).testBit (5:Fin 6).val=true)))
      (((ss 5).mpr (by decide : ((36:Nat).testBit (5:Fin 6).val=true))).symm)
      (edge.symm)
      npy
      (fun h => (by decide : ¬((9:Nat).testBit (5:Fin 6).val=true)) ((sp 5).mp h))
      ps
      npa
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
      (fun h => (fun h => (by decide : ¬((36:Nat).testBit (3:Fin 6).val=true)) ((ss 3).mp h)) h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (3:Fin 6).val=true)) ((sa 3).mp h)) h.symm)
      (fun h => nsy h.symm)
      (fun h => nay h.symm)
      (fun h => (fun h => (by decide : ¬((21:Nat).testBit (5:Fin 6).val=true)) ((sa 5).mp h)) h.symm)

import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit

/-!
# pk_free_six_hole_mask27_forces_independent_pure_guards

Topic: graphs   Node: 3c5d7543b139

Provenance: helper lemma. Structural pursuit step for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiment 46301.

In a six-vertex-path-free graph with an induced six-cycle, vertices of the three different pure antipodal cycle-contact types that all avoid a vertex with contacts 0, 1, 3, 4 are pairwise nonadjacent.
-/

theorem pk_free_six_hole_mask27_forces_independent_pure_guards {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (p0 p1 p2 y : V) (s0 : Op606Pure.signature f 0 p0) (s1 : Op606Pure.signature f 1 p1)
    (s2 : Op606Pure.signature f 2 p2) (sy : Op606Force.sign f y 27)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    ¬G.Adj p0 p1 ∧ ¬G.Adj p0 p2 ∧ ¬G.Adj p1 p2 := by
  have n02 : ¬G.Adj p0 p2 := by
    intro cross
    exact Op606Pure.path6 G hp (f 1) y (f 3) p0 p2 (f 5)
      (((sy 1).mpr (by decide : (27:Nat).testBit 1=true)).symm)
      ((((sy 3).mpr (by decide : (27:Nat).testBit 3=true)).symm).symm)
      (((s0 3).mpr (by decide : Op606Pure.grp (3:Fin 6)=0)).symm)
      (cross)
      ((((s2 5).mpr (by decide : Op606Pure.grp (5:Fin 6)=2)).symm).symm)
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=0)) ((s0 1).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=2)) ((s2 1).mp h.symm)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp h)))
      ((fun h => ((fun h => ny0 h.symm)) h.symm))
      ((fun h => ((fun h => ny2 h.symm)) h.symm))
      ((fun h => ((fun h => (by decide : ¬((27:Nat).testBit 5=true)) ((sy 5).mp h.symm))) h.symm))
      ((fun h => (by decide : ¬(Op606Pure.grp (3:Fin 6)=2)) ((s2 3).mp h.symm)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h)))
      ((fun h => ((fun h => (by decide : ¬(Op606Pure.grp (5:Fin 6)=0)) ((s0 5).mp h.symm))) h.symm))
  have n12 : ¬G.Adj p1 p2 := by
    intro cross
    exact Op606Pure.path6 G hp (f 0) y (f 3) (f 2) p2 p1
      (((sy 0).mpr (by decide : (27:Nat).testBit 0=true)).symm)
      ((((sy 3).mpr (by decide : (27:Nat).testBit 3=true)).symm).symm)
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3)).symm)
      (((s2 2).mpr (by decide : Op606Pure.grp (2:Fin 6)=2)).symm)
      ((cross).symm)
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(Op606Pure.grp (0:Fin 6)=2)) ((s2 0).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (0:Fin 6)=1)) ((s1 0).mp h.symm)))
      ((fun h => ((fun h => (by decide : ¬((27:Nat).testBit 2=true)) ((sy 2).mp h.symm))) h.symm))
      ((fun h => ((fun h => ny2 h.symm)) h.symm))
      ((fun h => ((fun h => ny1 h.symm)) h.symm))
      ((fun h => (by decide : ¬(Op606Pure.grp (3:Fin 6)=2)) ((s2 3).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (3:Fin 6)=1)) ((s1 3).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (2:Fin 6)=1)) ((s1 2).mp h.symm)))
  refine ⟨?_,n02,n12⟩
  intro cross
  rcases Op606Pure.forces G hp f (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
    s0 s1 s2 cross with h|h
  · exact n02 h
  · exact n12 h

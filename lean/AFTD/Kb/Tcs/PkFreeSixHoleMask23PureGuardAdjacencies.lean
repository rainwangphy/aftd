import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit

/-!
# pk_free_six_hole_mask23_pure_guard_adjacencies

Topic: graphs   Node: bc5e0b87ee35

Provenance: helper lemma. Structural pursuit step for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiment 46303.

In a six-vertex-path-free graph with an induced six-cycle, three vertices of the different pure antipodal cycle-contact types that all avoid a vertex with contacts 0, 1, 2, 4 have no edge between the first and third, and their other two potential edges are either both present or both absent.
-/

theorem pk_free_six_hole_mask23_pure_guard_adjacencies {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (p0 p1 p2 y : V) (s0 : Op606Pure.signature f 0 p0) (s1 : Op606Pure.signature f 1 p1)
    (s2 : Op606Pure.signature f 2 p2) (sy : Op606Force.sign f y 23)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    ¬G.Adj p0 p2 ∧ (G.Adj p0 p1 ↔ G.Adj p1 p2) := by
  have n02 : ¬G.Adj p0 p2 := by
    intro cross
    exact Op606Pure.path6 G hp (f 1) y (f 4) (f 3) p0 p2
      (((sy 1).mpr (by decide : (23:Nat).testBit 1=true)).symm)
      ((((sy 4).mpr (by decide : (23:Nat).testBit 4=true)).symm).symm)
      ((f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4)).symm)
      (((s0 3).mpr (by decide : Op606Pure.grp (3:Fin 6)=0)).symm)
      (cross)
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=0)) ((s0 1).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=2)) ((s2 1).mp h.symm)))
      ((fun h => ((fun h => (by decide : ¬((23:Nat).testBit 3=true)) ((sy 3).mp h.symm))) h.symm))
      ((fun h => ((fun h => ny0 h.symm)) h.symm))
      ((fun h => ((fun h => ny2 h.symm)) h.symm))
      ((fun h => (by decide : ¬(Op606Pure.grp (4:Fin 6)=0)) ((s0 4).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (4:Fin 6)=2)) ((s2 4).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (3:Fin 6)=2)) ((s2 3).mp h.symm)))
  refine ⟨n02,?_⟩
  constructor
  · intro h01
    rcases Op606Pure.forces G hp f (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
      s0 s1 s2 h01 with h|h
    · exact (n02 h).elim
    · exact h
  · intro h12
    rcases Op606Pure.forces G hp f (a:=1) (b:=2) (c:=0) (by decide) (by decide) (by decide)
      s1 s2 s0 h12 with h|h
    · exact h.symm
    · exact (n02 h.symm).elim

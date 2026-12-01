import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# pk_free_six_hole_mask31_forces_independent_pure_guards

Topic: graphs   Node: 0bc4ef3e3908

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46383 and 46385.

In a graph without an induced six-vertex path, fix an induced six-cycle. If three vertices have exactly the three distinct antipodal pairs as their respective cycle neighborhoods, and a fourth vertex sees exactly sites 0 through 4 and avoids all three, then those three vertices are pairwise nonadjacent.
-/

theorem pk_free_six_hole_mask31_forces_independent_pure_guards {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (p0 p1 p2 y : V) (s0 : Op606Pure.signature f 0 p0) (s1 : Op606Pure.signature f 1 p1)
    (s2 : Op606Pure.signature f 2 p2) (sy : Op606Force.sign f y 31)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    ¬G.Adj p0 p1 ∧ ¬G.Adj p0 p2 ∧ ¬G.Adj p1 p2 := by
  have n02 : ¬G.Adj p0 p2 := by
    intro cross
    exact Op606Pure.path6 G hp (f 1) y (f 3) p0 p2 (f 5)
      (((sy 1).mpr (by decide : (31:Nat).testBit 1=true)).symm)
      ((((sy 3).mpr (by decide : (31:Nat).testBit 3=true)).symm).symm)
      (((s0 3).mpr (by decide : Op606Pure.grp (3:Fin 6)=0)).symm)
      (cross)
      ((((s2 5).mpr (by decide : Op606Pure.grp (5:Fin 6)=2)).symm).symm)
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp h)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=0)) ((s0 1).mp h.symm)))
      ((fun h => (by decide : ¬(Op606Pure.grp (1:Fin 6)=2)) ((s2 1).mp h.symm)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp h)))
      ((fun h => ((fun h => ny0 h.symm)) h.symm))
      ((fun h => ((fun h => ny2 h.symm)) h.symm))
      ((fun h => ((fun h => (by decide : ¬((31:Nat).testBit 5=true)) ((sy 5).mp h.symm))) h.symm))
      ((fun h => (by decide : ¬(Op606Pure.grp (3:Fin 6)=2)) ((s2 3).mp h.symm)))
      ((fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h)))
      ((fun h => ((fun h => (by decide : ¬(Op606Pure.grp (5:Fin 6)=0)) ((s0 5).mp h.symm))) h.symm))
  have n12 : ¬G.Adj p1 p2 := by
    intro cross
    exact Op606Pure.path6 G hp (f 3) y (f 0) (f 5) p2 p1
      ((sy 3).mpr (by decide)).symm
      ((sy 0).mpr (by decide))
      (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5))
      ((s2 5).mpr (by decide)).symm
      cross.symm
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 0) (f.map_rel_iff.mp h))
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
      (fun h => (by decide : Op606Pure.grp 3 ≠ 2) ((s2 3).mp h.symm))
      (fun h => (by decide : Op606Pure.grp 3 ≠ 1) ((s1 3).mp h.symm))
      (fun h => (by decide : ¬(31:Nat).testBit (5:Fin 6).val=true) ((sy 5).mp h))
      ny2 ny1
      (fun h => (by decide : Op606Pure.grp 0 ≠ 2) ((s2 0).mp h.symm))
      (fun h => (by decide : Op606Pure.grp 0 ≠ 1) ((s1 0).mp h.symm))
      (fun h => (by decide : Op606Pure.grp 5 ≠ 1) ((s1 5).mp h.symm))
  refine ⟨?_,n02,n12⟩
  intro cross
  rcases Op606Pure.forces G hp f (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
    s0 s1 s2 cross with h|h
  · exact n02 h
  · exact n12 h

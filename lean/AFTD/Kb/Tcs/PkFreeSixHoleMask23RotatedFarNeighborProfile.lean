import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_six_hole_mask23_rotated_far_neighbor_profile

Topic: graphs   Node: 8306248ff71c

Provenance: helper lemma. Structural step for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46319, 46321 and 46327.

For the independent pure-guard mask-23 configuration, suppose a vertex x has cycle contacts 1 and 5, optionally 0, sees the mask-23 exit and the first pure gate, and misses the original far vertex and the other two pure gates. If w is adjacent to x and has no neighbors among cycle sites 2, 3, 4, the original far vertex and the other two pure gates, then w has the same pair of possible cycle-contact patterns and also sees the first pure gate and the mask-23 exit.
-/

theorem pk_free_six_hole_mask23_rotated_far_neighbor_profile {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y x w : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 23)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2)
    (sx : Op606Force.sign f x 34 ∨ Op606Force.sign f x 35)
    (xp0 : G.Adj x p0) (xy : G.Adj x y) (xr : ¬G.Adj x r)
    (xp1 : ¬G.Adj x p1) (xp2 : ¬G.Adj x p2) (xw : G.Adj x w)
    (w2 : ¬G.Adj w (f 2)) (w3 : ¬G.Adj w (f 3)) (w4 : ¬G.Adj w (f 4))
    (wp1 : ¬G.Adj w p1) (wr : ¬G.Adj w r) (wp2 : ¬G.Adj w p2) :
    (Op606Force.sign f w 34 ∨ Op606Force.sign f w 35) ∧ G.Adj w p0 ∧ G.Adj w y := by
  have x1 : G.Adj x (f 1) := by
    rcases sx with h | h
    · exact (h 1).mpr (by decide)
    · exact (h 1).mpr (by decide)
  have nx2 : ¬G.Adj x (f 2) := by
    intro hx2
    rcases sx with h | h
    · revert hx2; exact (by decide : ¬((34:Nat).testBit 2=true)) ∘ (h 2).mp
    · revert hx2; exact (by decide : ¬((35:Nat).testBit 2=true)) ∘ (h 2).mp
  have nx3 : ¬G.Adj x (f 3) := by
    intro hx3
    rcases sx with h | h
    · revert hx3; exact (by decide : ¬((34:Nat).testBit 3=true)) ∘ (h 3).mp
    · revert hx3; exact (by decide : ¬((35:Nat).testBit 3=true)) ∘ (h 3).mp
  have nx4 : ¬G.Adj x (f 4) := by
    intro hx4
    rcases sx with h | h
    · revert hx4; exact (by decide : ¬((34:Nat).testBit 4=true)) ∘ (h 4).mp
    · revert hx4; exact (by decide : ¬((35:Nat).testBit 4=true)) ∘ (h 4).mp
  have x5 : G.Adj x (f 5) := by
    rcases sx with h | h
    · exact (h 5).mpr (by decide)
    · exact (h 5).mpr (by decide)
  have wf1 : G.Adj w (f 1) := by
    by_contra hw1
    exact Op606Pure.path6 G hp (f 4) (f 3) (f 2) (f 1) x w
      (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (x1.symm)
      (xw)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 4 2) (f.map_rel_iff.mp h))
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 4 1) (f.map_rel_iff.mp h))
      (fun h => nx4 h.symm)
      (fun h => w4 h.symm)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 1) (f.map_rel_iff.mp h))
      (fun h => nx3 h.symm)
      (fun h => w3 h.symm)
      (fun h => nx2 h.symm)
      (fun h => w2 h.symm)
      (fun h => hw1 h.symm)
  have wf5 : G.Adj w (f 5) := by
    by_contra hw5
    exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) (f 5) x w
      (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (x5.symm)
      (xw)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp h))
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp h))
      (fun h => nx2 h.symm)
      (fun h => w2 h.symm)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
      (fun h => nx3 h.symm)
      (fun h => w3 h.symm)
      (fun h => nx4 h.symm)
      (fun h => w4 h.symm)
      (fun h => hw5 h.symm)
  have wp0 : G.Adj w p0 := by
    by_contra hwp0
    exact Op606Pure.path6 G hp (f 4) p1 r p0 x w
      (((s1 4).mpr (by decide : (18:Nat).testBit 4 = true)).symm)
      (rp1.symm)
      (rp0)
      (xp0.symm)
      (xw)
      (fun h => (far 4).2 h.symm)
      (fun h => (by decide : ¬((9:Nat).testBit 4 = true)) ((s0 4).mp h.symm))
      (fun h => nx4 h.symm)
      (fun h => w4 h.symm)
      (fun h => n01 h.symm)
      (fun h => xp1 h.symm)
      (fun h => wp1 h.symm)
      (fun h => xr h.symm)
      (fun h => wr h.symm)
      (fun h => hwp0 h.symm)
  have wy : G.Adj w y := by
    by_contra hwy
    exact Op606Pure.path6 G hp y (f 2) (f 3) p0 w (f 5)
      ((sy 2).mpr (by decide : (23:Nat).testBit 2 = true))
      (f.map_rel_iff.mpr (by decide))
      (((s0 3).mpr (by decide : (9:Nat).testBit 3 = true)).symm)
      (wp0.symm)
      (wf5)
      (fun h => (by decide : ¬((23:Nat).testBit 3 = true)) ((sy 3).mp h))
      (ny0)
      (fun h => hwy h.symm)
      (fun h => (by decide : ¬((23:Nat).testBit 5 = true)) ((sy 5).mp h))
      (fun h => (by decide : ¬((9:Nat).testBit 2 = true)) ((s0 2).mp h.symm))
      (fun h => w2 h.symm)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp h))
      (fun h => w3 h.symm)
      (fun h => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp h))
      (fun h => (by decide : ¬((9:Nat).testBit 5 = true)) ((s0 5).mp h))
  have sw : Op606Force.sign f w 34 ∨ Op606Force.sign f w 35 := by
    by_cases hw0 : G.Adj w (f 0)
    · right
      intro i
      fin_cases i
      · constructor
        · intro _; decide
        · intro _; exact hw0
      · constructor
        · intro _; decide
        · intro _; exact wf1
      · constructor
        · intro h; exact (w2 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro h; exact (w3 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro h; exact (w4 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro _; decide
        · intro _; exact wf5
    · left
      intro i
      fin_cases i
      · constructor
        · intro h; exact (hw0 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro _; decide
        · intro _; exact wf1
      · constructor
        · intro h; exact (w2 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro h; exact (w3 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro h; exact (w4 h).elim
        · intro h; exact absurd h (by decide)
      · constructor
        · intro _; decide
        · intro _; exact wf5
  exact ⟨sw, wp0, wy⟩

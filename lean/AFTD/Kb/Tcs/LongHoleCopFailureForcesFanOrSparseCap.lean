import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_failure_forces_fan_or_sparse_cap

Topic: graphs   Node: 7a703f669523

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/pdf/2001.00477#page=3 at cutoffs at least seven. Extends long_hole_cop_failure_forces_fan_or_asteroidal_caps via the strict increase proved in long_hole_unblocked_forces_sparse_charge.

Let c be at least three. If a finite connected graph with no induced cycle longer than c+3 defeats c cops, then one of two configurations occurs. The first consists of an induced path on c+2 vertices numbered 0 through c+1, with site 0 of degree at least c+2. For each j from 2 to c+1 there is a vertex outside the path adjacent on it exactly to 0 and j. In the second configuration a vertex x of degree at least c+2 lies outside two induced cycles, both of length c+3. It has at most one neighbor on the second cycle. On the first cycle, numbered 0 through c+2, its neighbors are exactly sites 0 and 1. Some neighbor of x sees site 2, misses 1 and sees 0 or c+2. Some neighbor of x sees c+2, misses 0 and sees 1 or 2. The two cycles may overlap.
-/

namespace LongHoleShade
open LongHoleTrace LongHolePair LongHoleRoom LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {H : Set V} {p : ℕ → V} {a b x : V}
set_option maxHeartbeats 1200000

theorem outside (pc : 3≤c) (h : Rim G c H p a b)
    (few : ∀ u∈H, ∀ v∈H, G.Adj x u → G.Adj x v → u=v) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x∉Set.range f ∧
      ∀ i j, G.Adj x (f i) → G.Adj x (f j) → i=j := by
  have path : Path G (front a p) (c+1) := by
    rcases h.path.push h.first.1 (by omega : 0<c) h.first.2 with w|⟨i,lo,hi,_⟩
    · exact w
    omega
  have miss (i) (lo : 1 ≤ i) (hi : i<c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact h.miss i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from h.link.symm)
    (by omega : 2≤c+1) le_rfl h.last miss
  have inside (i) : f i∈H := by
    rw [hf,h.sites]
    obtain ⟨_|(_|k),hi⟩ := i
    · exact .inr (.inl rfl)
    · exact .inl rfl
    exact .inr (.inr ⟨k,by omega,rfl⟩)
  have atmost (i j) (e : G.Adj x (f i)) (d : G.Adj x (f j)) : i=j :=
    f.injective (few _ (inside i) _ (inside j) e d)
  refine ⟨f,?_,atmost⟩
  rintro ⟨i,hi⟩
  let l : Fin (c+1+2) := ⟨if i.val=0 then c+2 else i.val-1,by split <;> omega⟩
  let r : Fin (c+1+2) := ⟨if i.val=c+2 then 0 else i.val+1,by split <;> omega⟩
  have left : G.Adj x (f l) := by
    rw [← hi,f.map_rel_iff,Op606Canonical.cycle_nat]
    simp only [l,ne_eq,Fin.ext_iff]
    split_ifs <;> omega
  have right : G.Adj x (f r) := by
    rw [← hi,f.map_rel_iff,Op606Canonical.cycle_nat]
    simp only [r,ne_eq,Fin.ext_iff]
    split_ifs <;> omega
  have e := congrArg Fin.val (atmost l r left right)
  dsimp only [l,r] at e
  split_ifs at e <;> omega

end LongHoleShade

theorem long_hole_cop_failure_forces_fan_or_sparse_cap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) :
    LongHoleShape.fan G c ∨ ∃ x, LongHoleShape.double G c x ∧
      ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x∉Set.range f ∧
        ∀ i j, G.Adj x (f i) → G.Adj x (f j) → i=j := by
  by_cases s : LongHoleFork.stopped G c
  · exact .inl (LongHoleShape.getFan pc s)
  obtain ⟨H,p,a,b,h,x,cx,few⟩ := long_hole_unblocked_forces_sparse_charge G hc c pc hh hl s
  exact .inr ⟨x,LongHoleShape.getDouble pc hh cx,LongHoleShade.outside pc h few⟩

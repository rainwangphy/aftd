import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumBranchForcesAllSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesFrontGain
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateExcludesFullLosses
import AFTD.Kb.Tcs.LongHoleUnblockedCommonCapCenters
import AFTD.Kb.Tcs.LongHoleUnblockedCoreGrowth
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumEndpointAttack
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
import AFTD.Kb.Tcs.LongHoleFullRegionUncoveredExit
import AFTD.Kb.Tcs.LongHoleGateMissForcesCommonContacts
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
import AFTD.Kb.Tcs.LongHoleUnblockedEndpointGuardsShift
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_entrance_is_private_to_region

Topic: graphs   Node: 2ebe989c1b1f

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite simple graph without induced cycles longer than c+3, without a pendant on an induced (c+3)-cycle, and without a stopped full line. Let S be a connected minimum full losing region off an induced path P on c sites with a full loss at r in S. If a vertex a touching S sees just the first site on P, there is an edge yw in S with a seeing y but missing w such that every neighbor of a outside the closed neighborhood of P lies in S and is adjacent to y or w.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 1700000

theorem long_hole_unblocked_entrance_is_private_to_region {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S : Set V} {r a v : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (ga : LongHoleRoom.gate G p (c-1) a) (hv : v∈S) (av : G.Adj a v) :
    ∃ y∈S, ∃ w∈S, G.Adj a y ∧ G.Adj y w ∧ ¬G.Adj a w ∧
      ∀ z∈LongHoleRoom.safe G p (c-1), G.Adj a z → z∈S ∧ (G.Adj z y ∨ G.Adj z w) := by
  obtain ⟨x,j,xr,sx,jc,lx⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xs : x∈S := xr.elim (fun e => e.symm ▸ hr)
    (fun e => rm.closed _ hr _ (dropSafe pc sx) e.symm)
  obtain ⟨T,xt,t⟩ := getBranch pc rm ga hv av xs sx jc lx
  obtain ⟨b,w,d,wt,bw⟩ := LongHoleFork.opposite pc bs t
  obtain ⟨u,ut,y,hy,yu,out⟩ : ∃ u∈T, ∃ y∈S, G.Adj y u ∧ y∉T := by
    by_contra no
    have cl : HolePacking.sealed G S T := by
      intro z hz y hy zy
      exact Classical.byContradiction (fun neg => no ⟨z,hz,y,hy,zy.symm,neg⟩)
    exact t.proper (Set.Subset.antisymm t.sub
      (LongHoleSquare.sealSubset cl Set.Subset.rfl cs xs xt))
  obtain ⟨ay,by'⟩ := LongHoleFork.wall pc hh t d wt bw ut hy yu out
  have h : Rim G c (sites (front a p) y b c) (front a p) y b :=
    ⟨t.room.path,internal pc rm hy ay.symm,d.1,d.2,by'.symm,fun _ => Iff.rfl⟩
  have sw := t.room.outside wt
  have wy := LongHolePlain.fill pc np h.reverse (fun i _ => sw (c-i) (by omega)) bw
  refine ⟨y,hy,w,t.sub wt,ay,wy.symm,fun e => sw 0 (by omega) (.inr e.symm),?_⟩
  intro z sz az
  by_cases zb : G.Adj z b
  · have h' := LongHoleUp.center h sz az.symm zb
    have zw := (LongHolePlain.fill pc np h'.reverse (fun i _ => sw (c-i) (by omega)) bw).symm
    exact ⟨rm.closed _ (t.sub wt) _ sz zw.symm,.inr zw⟩
  have zy := LongHolePlain.pull pc np h sz az.symm (fun e => zb (e.resolve_left (fun eq =>
    sz (c-1) (by omega) (.inr (eq.symm ▸ (show G.Adj b (p (c-1)) from by
      simpa only [LongHoleRoom.back,Nat.sub_zero] using (d.gateBack pc).1))))))
  exact ⟨rm.closed _ hy _ sz zy.symm,.inl zy⟩

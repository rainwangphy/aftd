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

/-!
# long_hole_opposed_missed_gates_touch

Topic: graphs   Node: bb20434a480f

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite simple graph without induced cycles longer than c+3 and without a pendant on an induced (c+3)-cycle. In a region S off a path P of c sites, let r have neighbors x,t in S. Suppose a first gate g sees x and a last gate f sees t, and both miss r. Then f and g are adjacent.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 1700000

theorem long_hole_opposed_missed_gates_touch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S : Set V} {r g f x t : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3))
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S)
    (gg : LongHoleRoom.gate G p (c-1) g) (hx : x∈S) (xr : G.Adj x r)
    (gx : G.Adj g x) (gr : ¬G.Adj g r)
    (gf : LongHoleRoom.gate G (LongHoleRoom.back p (c-1)) (c-1) f)
    (ht : t∈S) (tr : G.Adj t r) (ft : G.Adj f t) (fr : ¬G.Adj f r) :
    G.Adj g f := by
  by_contra no
  have path := pushPath pc rm.path gg
  have sr := safeAdd pc rm hr gg (fun v => gr v.symm)
  have last : G.Adj f (front g p c) := by
    rw [show c=c-1+1 by omega]
    change G.Adj f (p (c-1))
    simpa only [LongHoleRoom.back,Nat.sub_zero] using gf.1
  have miss (i) (hi : i<c) : ¬near G f (front g p i) := by
    obtain _|i := i
    · rintro (fg|fg)
      · exact gf.2 (c-1) (by omega) (by omega) (.inr (by
          rw [LongHoleRoom.back,Nat.sub_self]; exact fg.symm ▸ gg.1))
      exact no fg.symm
    have s := gf.2 (c-1-i) (by omega) (by omega)
    rwa [LongHoleRoom.back,Nat.sub_sub_self (by omega : i≤c-1)] at s
  have block (y) (hy : y∈S) (yr : G.Adj y r) (gy : G.Adj g y) (yf : G.Adj y f) : False := by
    have h : Rim G c (sites (front g p) y f c) (front g p) y f :=
      ⟨path,internal pc rm hy gy.symm,last,miss,yf,fun _ => Iff.rfl⟩
    exact fr (LongHolePlain.fill pc np h sr yr).symm
  have tg : ¬G.Adj t g := fun w => block t ht tr w.symm ft.symm
  obtain ⟨U,ru,off,cl,conn⟩ := HolePacking.region sr G
  have tu := cl _ ru _ (safeAdd pc rm ht gg tg) tr.symm
  exact block x hx xr gx (LongHoleRoom.cross pc hh path (internal pc rm hx gx.symm) ru xr
    off conn tu ft.symm last miss)

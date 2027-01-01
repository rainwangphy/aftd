import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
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
# long_hole_cop_failure_forces_fan_pan_or_prism

Topic: graphs   Node: 4d9f8ac1c0d6

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/pdf/2001.00477#page=3 for cutoffs at least seven. Uses the OP-606 pursuit, long_hole_unblocked_forces_pan_or_prism and the high-degree fan lemma.

Let c be at least three. If c cops have no winning strategy on a finite connected simple graph with no induced cycle of length at least c+4, at least one of the following three configurations occurs. First, there is an induced path on c+2 vertices numbered 0 through c+1, with site 0 of degree at least c+2. For each j from 2 to c+1 some vertex outside the path has precisely sites 0 and j as neighbors on the path. Second, an induced cycle of length c+3 has an outside vertex adjacent to exactly one vertex on the cycle. Third, an induced path p of c edges has two closing pairs a,b and u,v. Each gives an induced cycle of length c+3, in cyclic order a,p(0),...,p(c),b and u,p(0),...,p(c),v respectively. The edges a-u and b-v are present and the edges a-v and u-b are absent. The third configuration is an induced prism with connecting paths of lengths c, one and one.
-/

theorem long_hole_cop_failure_forces_fan_pan_or_prism {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) :
    LongHoleShape.fan G c ∨ LongHolePan.HasPan G (c+3) ∨ LongHolePlain.prism G c := by
  by_cases s : LongHoleFork.stopped G c
  · exact .inl (LongHoleShape.getFan pc s)
  exact .inr (long_hole_unblocked_forces_pan_or_prism G hc c pc hh hl s)

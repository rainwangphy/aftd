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
# long_hole_cop_failure_forces_pan_or_fan

Topic: graphs   Node: c03e6fa3b7c4

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for t at least 7. Compare Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 on missing lengths, long_hole_cop_failure_forces_overlapping_cycles and long_hole_cop_failure_forces_fan_pan_or_prism. Uses OP-606 pursuit.

In any finite connected simple graph G with decidable adjacency, let c be a natural number at least 3. Suppose G has no induced cycle of length at least c+4 and c cops have no winning strategy on G. The conclusion is A or (B and (C or D)), using all four predicates below.
A is LongHolePan.HasPan G (c+3). An outside vertex has exactly one neighbor on an induced (c+3)-cycle.
B is LongHoleShape.fan G c. An induced path f(0),...,f(c+1) starts at a vertex of degree at least c+2 and for each j from 2 to c+1 an outside witness sees exactly f(0), f(j) on that path.
C is LongHoleFork.stopped G c. There is a full losing position for the cops on a path of c sites, with the robber outside its closed neighborhood. Some neighbor of the robber sees only the first site on the path, and after prepending this neighbor there is no adjacent robber reply clear of the extended path that loses for the cops with a single vacancy on it.
D is the following universal statement. For every natural m and every map p from the natural numbers into the vertices, suppose LongHolePair.Path G p m and LongHoleWindow.clearArc G p c i for every natural i with i+c at most m. Then some vertex x in LongHoleRoom.safe G p m has degree at least c+2 and satisfies LongHoleComplete.rich G c x. Here p(0),...,p(m) is an induced path. The arc condition means that if p(i),...,p(i+c),a,b form an induced cycle in this order, then a equals or touches some earlier p(j) with j<i. The safe set lies outside the closed neighborhood of the path and contains every such vertex. The predicate rich requires the same fan pattern as B on some induced path, now with witnesses for every j from 1 through c+1, and with x itself the witness for the last site.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2000000

theorem long_hole_cop_failure_forces_pan_or_fan {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) :
    LongHolePan.HasPan G (c+3) ∨ (LongHoleShape.fan G c ∧
      (LongHoleFork.stopped G c ∨
        ∀ (m : ℕ) (p : ℕ → V), LongHolePair.Path G p m →
          (∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) →
        ∃ x∈LongHoleRoom.safe G p m, c+2 ≤ G.degree x ∧ LongHoleComplete.rich G c x)) := by
  by_cases np : LongHolePan.HasPan G (c+3)
  · exact .inl np
  right
  by_cases st : LongHoleFork.stopped G c
  · exact ⟨LongHoleShape.getFan pc st,.inl st⟩
  have get (m : ℕ) (p : ℕ → V) (path : Path G p m)
      (arcs : ∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) :
      ∃ x∈safe G p m, c+2 ≤ G.degree x ∧ LongHoleComplete.rich G c x := by
    obtain ⟨D,sub,_,_,full⟩ := long_hole_full_region_off_open_path G hc c pc hh hl p m path arcs
    obtain ⟨S,q,r,a,w,sd,bs,_,rm,hr,l,ga,hw,aw⟩ := LongHoleFork.shrink hc full
    obtain ⟨T,_,_,t,sm⟩ := LongHoleFork.pick pc st rm hr l ga hw aw
    obtain ⟨x,xt,hd,rich⟩ := long_hole_unblocked_minimum_branch_forces_all_spokes pc hh st np bs t sm
    exact ⟨x,sub (sd (t.sub xt)),hd,rich⟩
  have single : Path G (fun _ => hc.nonempty.some) 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  obtain ⟨x,_,_,f,deg,all⟩ := get 0 _ single (fun i hi => by omega)
  refine ⟨⟨f,deg,?_⟩,.inr get⟩
  intro j hj
  obtain ⟨y,_,ne,hit⟩ := all j (by omega)
  exact ⟨y,ne,hit⟩

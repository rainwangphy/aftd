import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShortcutThreeCaps
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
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
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps

/-!
# long_hole_cop_failure_forces_prism_with_shortcut

Topic: graphs   Node: 8570570310e4

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 in the range t at least 7. Theorem 0.1 gives c+1, Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 gives c for a missing hole length. Strengthens long_hole_cop_failure_forces_three_caps_off_short_paths via the OP-606 pursuit method.

Suppose c is at least three and a finite connected simple graph has no induced cycle longer than c+3 and cannot be won by c cops. Assume that no vertex outside any induced (c+3)-cycle has exactly one neighbor on it. Also exclude an induced path f(0),...,f(c+1) whose initial vertex has degree at least c+2 and for which, for every j from 2 through c+1, some outside vertex sees exactly f(0) and f(j) on this path. Fix any induced path p(0),...,p(m) such that for every i with i+c at most m and every induced cycle in cyclic order p(i),...,p(i+c),a,r, the vertex a equals or is adjacent to p(j) for some j<i. There are two induced (c+3)-cycles in orders d,q(0),...,q(c),e and k,q(0),...,q(c),b, with edges dk and eb and nonedges db and ke. A vertex x of degree at least c+2 lies outside the closed neighborhood of the first cycle and sees k,b and a vertex v outside that cycle whose only neighbors on it are q(i),q(i+1) for some 0<i<i+1<c. A vertex z sees q(1) and e, is neither equal nor adjacent to any of k,q(2),...,q(c), and sees at least one of q(0) and b. It has a neighbor s that is neither equal nor adjacent to any of q(1),...,q(c),e. Moreover k,x,s are all outside the closed neighborhood of the prescribed path p.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 1700000

theorem long_hole_cop_failure_forces_prism_with_shortcut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) :
    LongHoleShape.fan G c ∨ LongHolePan.HasPan G (c+3) ∨
    ∀ (m : ℕ) (p : ℕ → V), LongHolePair.Path G p m →
      (∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) →
    ∃ (q : ℕ → V) (d e k b x z s v : V) (i : ℕ),
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q d e c) q d e ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q k b c) q k b ∧
      G.Adj d k ∧ G.Adj e b ∧ ¬G.Adj d b ∧ ¬G.Adj k e ∧
      k∈LongHoleRoom.safe G p m ∧ x∈LongHoleRoom.safe G p m ∧ s∈LongHoleRoom.safe G p m ∧ c+2 ≤ G.degree x ∧
      x∈LongHoleRoom.safe G q c ∧ ¬LongHoleTrace.near G x d ∧ ¬LongHoleTrace.near G x e ∧
      G.Adj k x ∧ G.Adj b x ∧ G.Adj x v ∧ 0 < i ∧ i+1<c ∧
      (∀ w∈LongHoleRigid.sites q d e c, v≠w ∧ (G.Adj v w ↔ w=q i ∨ w=q (i+1))) ∧
      G.Adj z (q 1) ∧ G.Adj z e ∧ (∀ j, 2≤j → j≤c → ¬LongHoleTrace.near G z (q j)) ∧
      ¬LongHoleTrace.near G z k ∧ (G.Adj z (q 0) ∨ G.Adj z b) ∧
      G.Adj s z ∧ (∀ j, 1 ≤ j → j≤c → ¬LongHoleTrace.near G s (q j)) ∧
      ¬LongHoleTrace.near G s e := by
  by_cases st : LongHoleFork.stopped G c
  · exact .inl (LongHoleShape.getFan pc st)
  by_cases np : LongHolePan.HasPan G (c+3)
  · exact .inr (.inl np)
  right
  right
  intro m p path arcs
  obtain ⟨D,sub,_,_,full⟩ := long_hole_full_region_off_open_path G hc c pc hh hl p m path arcs
  obtain ⟨S,t,r,a,w,sd,bs,cs,rm,hr,l,ga,hw,aw⟩ := LongHoleFork.shrink hc full
  obtain ⟨q,d,e,k,b,x,z,s,v,i,h,f,dk,eb,db,ke,ks,xs,ss,rest⟩ :=
    long_hole_unblocked_shortcut_three_caps G c pc hh st np bs rm hr l ga hw aw cs
  exact ⟨q,d,e,k,b,x,z,s,v,i,h,f,dk,eb,db,ke,sub (sd ks),sub (sd xs),sub (sd ss),rest⟩

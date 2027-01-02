import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumBranchOnHole
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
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
# long_hole_cop_failure_forces_high_degree_on_maximum_hole

Topic: graphs   Node: e8bdaa1573f9

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 in the range t at least 7. Compare Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 on missing lengths and the earlier long_hole_cop_failure_forces_high_degree_on_hole_or_cap. Uses the pursuit technique of OP-606.

Let c be at least three. In a finite connected simple graph with no induced cycle longer than c+3, assume that no vertex outside an induced (c+3)-cycle has exactly one neighbor on it. If c cops fail, some vertex on an induced (c+3)-cycle has degree at least c+2. There is also the following alternative. Either there is an induced path f(0),...,f(c+1) whose initial vertex has degree at least c+2 and for each j from 2 to c+1 some outside vertex sees precisely f(0), f(j) on the path, or the following holds for every prescribed induced path p(0),...,p(m) in the indicated order. Require that whenever p(i),...,p(i+c),a,b form an induced cycle in this order, with i+c at most m, a equals or touches some p(j) with j<i. Outside the closed neighborhood of such a path there exist two vertices x,r with degree of x at least c+2. Each lies on an induced (c+3)-cycle on which the other is an outside vertex seeing exactly that vertex and one of its two cycle neighbors.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2000000

theorem long_hole_cop_failure_forces_high_degree_on_maximum_hole {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (hl : ¬HasCopWinStrategy G c) :
    (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, c+2 ≤ G.degree (f ⟨1,by omega⟩)) ∧
    (LongHoleShape.fan G c ∨
      ∀ (m : ℕ) (p : ℕ → V), LongHolePair.Path G p m →
        (∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) →
      ∃ x∈LongHoleRoom.safe G p m, ∃ r∈LongHoleRoom.safe G p m, c+2 ≤ G.degree x ∧
        (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, r=f ⟨1,by omega⟩ ∧
          ∀ i, x ≠ f i ∧ (G.Adj x (f i) ↔ i.val=0 ∨ i.val=1)) ∧
        (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x=f ⟨1,by omega⟩ ∧
          ∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1))) := by
  by_cases st : LongHoleFork.stopped G c
  · refine ⟨?_,.inl (LongHoleShape.getFan pc st)⟩
    obtain ⟨p,r,a,h,ga,ar,hr,l,blk⟩ := st
    have path := pushPath pc h ga
    have off (i) (li : i< c) := hr i (by omega)
    have hi := LongHoleLocal.fullHigh pc h.walk path ar off l blk
    have long : Path G (front r (front a p)) (c+1) := by
      have m (i) (li : 1 ≤ i) (ui : i≤ c) : ¬near G r (front a p i) := by
        obtain _|i := i
        · omega
        exact off i (by omega)
      rcases path.push (x:=r) (show G.Adj r (front a p 0) from ar.symm)
          (by omega : 0<c) m with u|⟨i,lt,le,_⟩
      · exact u
      omega
    obtain ⟨w,wr,wc,wa,_,free⟩ := LongHoleSquare.postReply pc h.walk path ar off l blk (c-1) (by omega)
    have last : G.Adj w (front r (front a p) (c+1)) := by
      rw [show c+1=c-1+1+1 by omega]
      exact wc
    have skip (i) (li : 1 ≤ i) (ri : i<c+1) : ¬near G w (front r (front a p) i) := by
      obtain _|(_|i) := i
      · omega
      · exact wa
      exact free i (by omega) (by omega)
    obtain ⟨f,hf⟩ := long.loop (x:=w)
      (show G.Adj w (front r (front a p) 0) from wr) (by omega) le_rfl last skip
    exact ⟨f,by rw [hf]; exact hi.1⟩
  have get (m : ℕ) (p : ℕ → V) (path : Path G p m)
      (arcs : ∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) :
      ∃ x∈safe G p m, ∃ r∈safe G p m, c+2 ≤ G.degree x ∧
        (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, r=f ⟨1,by omega⟩ ∧
          ∀ i, x ≠ f i ∧ (G.Adj x (f i) ↔ i.val=0 ∨ i.val=1)) ∧
        (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x=f ⟨1,by omega⟩ ∧
          ∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1)) := by
    obtain ⟨D,sub,_,_,full⟩ := long_hole_full_region_off_open_path G hc c pc hh hl p m path arcs
    obtain ⟨S,q,r,a,w,sd,bs,_,rm,hr,l,ga,hw,aw⟩ := LongHoleFork.shrink hc full
    obtain ⟨T,_,_,t,sm⟩ := LongHoleFork.pick pc st rm hr l ga hw aw
    obtain ⟨x,xt,u,us,hd,f,g⟩ := long_hole_unblocked_minimum_branch_on_hole pc hh st np bs t sm
    exact ⟨x,sub (sd (t.sub xt)),u,sub (sd us),hd,f,g⟩
  have single : Path G (fun _ => hc.nonempty.some) 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  obtain ⟨x,_,_,_,hd,_,f,xf,_⟩ := get 0 _ single (fun i hi => by omega)
  exact ⟨⟨f,by rw [← xf]; exact hd⟩,.inr get⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedNearbyMissedEntrance
import AFTD.Kb.Tcs.LongHoleOpposedMissedGatesTouch
import AFTD.Kb.Tcs.LongHoleUnblockedEntranceIsPrivateToRegion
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
# long_hole_unblocked_extra_rear_neighbor

Topic: graphs   Node: 3d3c45c5933f

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. Let S be a minimum full losing region off an induced path P on c sites with a full loss at r in S. A first or last gate sees just the corresponding end of the path. Take S connected and q=P,e with an induced cycle d,P,e,r. A first gate g misses r and touches a neighbor of r in S. Then a last gate f of P touches g and misses r, and either sees e or cannot survive against any single-vacancy deployment on q.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_extra_rear_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p q : ℕ → V}
    {S H : Set V} {r g x d e : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front d p) r e)
    (path : LongHolePair.Path G q c) (eq : ∀ i, i<c → q i=p i) (_last : q c=e)
    (gg : LongHoleRoom.gate G p (c-1) g) (hx : x∈S) (xr : G.Adj x r)
    (gx : G.Adj g x) (gr : ¬G.Adj g r) :
    ∃ f, LongHoleRoom.gate G (LongHoleRoom.back p (c-1)) (c-1) f ∧
      G.Adj g f ∧ ¬G.Adj f r ∧ (G.Adj f e ∨ ∀ i, ¬LongHoleRoom.bad G q f c i) := by
  have rp := reverseRoom rm
  have l := LongHoleSquare.turn k
  obtain ⟨f,t,gf,ht,tr,ft,fr,hf⟩ := long_hole_unblocked_nearby_missed_entrance
    pc hh un np bs rp hr l (LongHoleLock.flipRim pc rm hr h)
  have meet := long_hole_opposed_missed_gates_touch pc hh np rm hr gg hx xr gx gr gf ht tr ft fr
  refine ⟨f,gf,meet,fr,hf.imp_right ?_⟩
  intro avoid i li
  obtain ⟨_,_,_,_,_,_,_,all⟩ := long_hole_unblocked_entrance_is_private_to_region
    pc hh un np bs cs rp hr l gf ht ft
  obtain ⟨v,vf,lv,off⟩ := align path.walk (le_refl c) li
  have sv : v∈safe G p (c-1) := fun j hj => by
    rw [← eq j (by omega)]
    exact off j (by omega) (by omega)
  have fc : G.Adj f (p (c-1)) := by simpa only [LongHoleRoom.back,Nat.sub_zero] using gf.1
  have fv := (vf.resolve_left (fun a => sv (c-1) le_rfl (.inr (a.symm ▸ fc)))).symm
  have vs := (all v (fun j hj => sv (c-1-j) (by omega)) fv).1
  have ro : LongHoleRoom.roster c c q = LongHoleRoom.roster c c p := by
    funext j
    simp only [LongHoleRoom.roster,pos,if_pos j.isLt,eq j.val j.isLt]
  have lose : bad G p v c c := by rwa [bad,← ro]
  exact avoid v vs (LongHoleSquare.turn lose) fv

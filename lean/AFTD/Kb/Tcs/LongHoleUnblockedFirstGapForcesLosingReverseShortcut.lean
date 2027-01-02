import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesLosingShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthOnLosingReplies
import AFTD.Kb.Tcs.LongHoleUnblockedLocalLossPersistence
import AFTD.Kb.Tcs.LongHoleUnblockedGainForcesShortcutOnSameHole
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapForcesReverseShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthWithoutMinimality
import AFTD.Kb.Tcs.LongHoleUnblockedEntranceIsPrivateToRegion
import AFTD.Kb.Tcs.LongHoleUnblockedShiftHasOneNewLosingRegion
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
# long_hole_unblocked_first_gap_forces_losing_reverse_shortcut

Topic: graphs   Node: 213834b990d8

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. With sites of an induced path P numbered 1 through c, mark a vertex if it defeats the c cops in a deployment on an induced path of c+1 sites containing sites 2 through c-1 of P. The deployment leaves one vacancy. If this vacancy is internal, the vertex must also be clear of the whole path. For an oriented induced path L with c+1 vertices, a last gate m and a vertex v, define supported(L,m,v) as follows. Take A to be all first gates of L seeing m. A vertex w seeing exactly the ends of L misses some z in A. Either w sees v and defeats the cops on z and all interior sites of L, or w sees another member of A nonadjacent to z and is marked relative to the first c sites of the reverse of L. Take q=g,P with P on c sites, and an induced cycle g,P,e,y. A vertex clear of q sees e. Suppose y loses against cops on a neighbor z of site one of P and sites 2 through c. Assume that every first gate of q missing e has no full P-loss in its closed neighborhood. Then supported(reverse(q),y,y) holds.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleLive
set_option maxHeartbeats 2800000
open LongHolePivot

theorem long_hole_unblocked_first_gap_forces_losing_reverse_shortcut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {H : Set V} {y e t z : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : LongHoleCircuit.Rim G c H q y e)
    (st : t∈LongHoleRoom.safe G q c) (te : G.Adj t e)
    (z1 : G.Adj z (q 1))
    (l : LongHoleRoom.bad G (LongHolePair.front z (fun i => q (i+1))) y c 1)
    (guardG : ∀ w, LongHoleRoom.gate G q c w → ¬G.Adj w e →
      ∀ v, LongHoleTrace.near G v w → ¬LongHoleRoom.bad G q v c 0) :
    LongHoleLive.supported G (LongHoleRoom.back q c) c y y := by
  by_contra no
  let p := LongHoleRoom.back q c
  have ty := LongHolePlain.fill pc np h.reverse (fun i _ => st (c-i) (by omega)) te.symm
  have stb := LongHoleLive.confined pc hh np h.reverse (fun i _ => st (c-i) (by omega))
    ty no
  have path : Path G (LongHoleRoom.back p c) (c-1) :=
    ⟨h.reverse.reverse.path.walk,fun i hi => h.reverse.reverse.path.edge _ (by omega),
      fun i j ij hj => h.reverse.reverse.path.far _ _ ij (by omega)⟩
  apply long_hole_unblocked_growth_on_losing_replies pc hh un np path stb
    ⟨e,⟨h.reverse.first,h.reverse.link⟩,fun _ _ _ => Iff.rfl⟩ (fun _ a => LongHolePivot.rev pc h.reverse a.1)
  intro b cb
  have ab := cb.1
  obtain ⟨w,wy,wb,tailw,lw,v,vw,lv⟩ := LongHoleReturn.reply pc ab.1 ab.2 z1 l
  have wc : near G w (q c) := by
    by_contra miss
    have sp (i) (lo : 1 ≤ i) (hi : i≤c) : ¬near G w (q i) := by
      rcases hi.lt_or_eq with lt|rfl
      · exact tailw i lo (by omega)
      exact miss
    have m := LongHoleReturn.opposite pc hh np h st te ab wy wb sp
    exact guardG w ⟨m.1,sp⟩ m.2 v vw lv
  have wc' := lastHit pc h.path tailw wc
  have tw : tail G p c w := fun i lo hi => tailw (c-i) (by omega) (by omega)
  have w0 : G.Adj w (p 0) := by simpa only [p,LongHoleRoom.back,Nat.sub_zero] using wc'
  have we : ¬near G w (p c) := fun e =>
    no ⟨w,⟨w0,lastHit pc h.reverse.path tw e,tw⟩,b,ab,fun e => wb (.inr e),.inl ⟨wy,lw⟩⟩
  refine ⟨w,LongHoleLive.joinClass no cb ?_ (fun e => wb (.inr e)),lw⟩
  exact ⟨⟨w0,fun i lo hi => by
    rcases hi.lt_or_eq with k|rfl
    · exact tw i lo (by omega)
    exact we⟩,wy⟩

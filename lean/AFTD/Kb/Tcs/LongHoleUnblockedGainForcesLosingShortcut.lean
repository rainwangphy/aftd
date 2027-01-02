import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapForcesLosingReverseShortcut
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_gain_forces_losing_shortcut

Topic: graphs   Node: 4a482ffbfb41

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. With sites of an induced path P numbered 1 through c, mark a vertex if it defeats the c cops in a deployment on an induced path of c+1 sites containing sites 2 through c-1 of P. The deployment leaves one vacancy. If this vacancy is internal, the vertex must also be clear of the whole path. For an oriented induced path L with c+1 vertices, a last gate m and a vertex v, define supported(L,m,v) as follows. Take A to be all first gates of L seeing m. A vertex w seeing exactly the ends of L misses some z in A. Either w sees v and defeats the cops on z and all interior sites of L, or w sees another member of A nonadjacent to z and is marked relative to the first c sites of the reverse of L. Let S be a minimum full losing region off an induced path P on c sites with a full loss at r in S. Take S connected, q=P,e and induced cycles a,P,b,r and g,P,e,x. Suppose x sees r and lies in a branch T off a,P where the cops win on P. Let u in S close every pair closed by r through P. Suppose g misses u and r and loses against u and sites 2 through c of P. Either supported(q,u,g) holds or there is a closure g,P,e,y (possibly y=x) with supported(reverse(g,P),y,y).
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHolePivot
set_option maxHeartbeats 2700000

theorem long_hole_unblocked_gain_forces_losing_shortcut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {S T H K : Set V} {r x a b g u : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (hr : r∈S) (k : LongHoleRoom.bad G q r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a q) r b)
    (t : LongHoleFork.Branch G c S T q a)
    (xt : x∈T) (xr : G.Adj x r)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G q z c c)
    (gr : ¬G.Adj g r)
    (f : LongHoleCircuit.Rim G c K (LongHolePair.front g q) x (q c))
    (path : LongHolePair.Path G q c)
    (cu : LongHoleUp.core G c q S r u) (gu : ¬G.Adj g u)
    (lg : LongHoleRoom.bad G (LongHolePair.front u (fun i => q (i+1))) g c c) :
    LongHoleLive.supported G q c u g ∨
    ∃ y, LongHoleRoom.gate G (LongHolePair.front g q) c y ∧ G.Adj y (q c) ∧
      LongHoleLive.supported G (LongHoleRoom.back (LongHolePair.front g q) c) c y y := by
  have rm := t.parent
  have gg := entrance pc f
  have xs := t.sub xt
  have same : ∀ i, i<c → q i=q i := fun i _ => rfl
  obtain ⟨d,fd,_,_,_⟩ := LongHoleSide.opposite pc hh un np bs rm hr k xs xr gr f
  have du := LongHoleUp.center fd (rm.outside cu.1) (cu.2 fd).1 (cu.2 fd).2
  have hq := LongHoleMerge.atEnd pc path same rfl du (rm.outside cu.1)
  have gq := (LongHoleMerge.atEnd pc path same rfl f (rm.outside xs)).first
  obtain ⟨s,_,ds,sq,_⟩ := LongHoleMerge.boundary pc un np rm hr k path same rfl fd
  have su := LongHolePlain.fill pc np hq sq ds
  rcases long_hole_unblocked_shift_forces_losing_shortcut_or_first_gap pc hh un np hq sq su gq gu lg
    with first|⟨z,az,y,sy,yg,ly⟩
  · exact .inl first
  right
  obtain ⟨_,_,_,_,_,_,_,all⟩ := long_hole_unblocked_entrance_is_private_to_region
    pc hh un np bs cs rm hr k gg xs f.first.1.symm
  have side := (long_hole_unblocked_new_gate_excludes_full_losses pc hh un np bs hr k h t
    xt xr guardT gr f).2
  have ro (u : V) : LongHoleRoom.roster c 0 (front u q) = LongHoleRoom.roster c c q := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  have guardG (w) (gw : gate G (front g q) c w) (we : ¬G.Adj w (q c))
      (v) (vw : near G v w) (lv : bad G (front g q) v c 0) : False := by
    have sw : w∈safe G q (c-1) := fun i hi => gw.2 (i+1) (by omega) (by omega)
    have ws := (all w sw gw.1.symm).1
    obtain ⟨wt,inside⟩ := side w ws gw.1.symm we
    have lose : bad G q v c c := by rwa [bad,← ro g]
    have sv : v∈safe G q (c-1) := by
      intro i hi hit
      apply lose
      refine Op606Rotation.covered_win ⟨⟨i,by omega⟩,flip ?_⟩
      simpa only [LongHoleRoom.roster,pos,if_pos (by omega : i<c)] using hit
    exact guardT v (vw.elim (fun e => e.symm ▸ wt)
      (fun wv => inside v (rm.closed _ ws _ sv wv.symm) wv.symm)) lose
  have yz : gate G (front g q) c y := by
    refine ⟨yg,?_⟩
    rintro (_|i) lo hi
    · omega
    exact sy i (by omega)
  have ye : G.Adj y (q c) := by
    by_contra no
    have gp : gate G q (c-1) z := ⟨az.1.1,fun i lo hi => az.1.2 i lo (by omega)⟩
    obtain ⟨v,vy,lv,_⟩ := align (pushPath pc rm.path gp).walk (Nat.zero_le c) ly
    apply guardG y yz no v vy
    rwa [bad,ro,← ro z]
  have fy : Rim G c (sites (front g q) y (q c) c) (front g q) y (q c) :=
    ⟨f.path,yz,f.last,f.miss,ye,fun _ => Iff.rfl⟩
  have sr := safeAdd pc rm hr gg (fun w => gr w.symm)
  have esc := long_hole_unblocked_first_gap_forces_losing_reverse_shortcut
    pc hh un np fy sr fd.link (z:=z) az.1.1 ly guardG
  exact ⟨y,yz,ye,esc⟩

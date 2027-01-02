import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
import AFTD.Kb.Tcs.LongHoleUnblockedCoreGrowth
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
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
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_opening_forces_front_gain

Topic: graphs   Node: 8a9614bc3819

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Fix an induced path P on c sites, numbered 1 to c. Let S be a minimum full losing region off its closed neighborhood. Let r be a full loser in S for P. The core consists of all vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Let r close the pair a,b with a at the first site, and let a neighbor x of r lie in a branch T off a,P within S. Suppose the original full line P wins throughout T. If x loses against a,P with one vacancy, then some private entrance g at the first site sees x and misses r. Moreover, for some core member u with the same private first entrances as r, the cops on u and 2 through c lose against g.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 3000000

theorem long_hole_unblocked_opening_forces_front_gain {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c j : ℕ} {p : ℕ → V} {S H T : Set V} {x r a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r) (l : LongHoleRoom.bad G (LongHolePair.front a p) x c j)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c)
    : ∃ u g, LongHoleUp.core G c p S r u ∧
      (∀ z, LongHoleRoom.gate G p (c-1) z → (G.Adj z r ↔ G.Adj z u)) ∧
      LongHoleRoom.gate G p (c-1) g ∧ G.Adj g x ∧ ¬G.Adj g r ∧
      LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) g c c := by
  have rm := t.parent
  have ga := t.door
  have s := t.room.outside xt
  have xb := LongHolePlain.fill pc np h s xr.symm
  have wins (z) (hz : z∈T) :
      CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back (front a p) c)) z := by
    by_contra losing
    have eq : LongHoleRoom.roster c c (LongHoleRoom.back (front a p) c) =
        LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
      funext i
      simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
      rw [show c-i.val=c-1-i.val+1 by omega]; rfl
    rw [eq] at losing
    have orig : bad G p z c c := by
      have rev := LongHoleSquare.turn (show bad G (LongHoleRoom.back p (c-1)) z c c from losing)
      have e' : LongHoleRoom.roster c c (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) =
          LongHoleRoom.roster c c p := by
        funext i
        simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
        rw [Nat.sub_sub_self (show i.val≤c-1 by omega)]
      rwa [bad,e'] at rev
    exact guardT z hz orig
  have pj : 0<j := by
    by_contra nj
    rw [show j=0 by omega] at l
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    unfold bad at l
    rw [eq] at l
    exact guardT x xt l


  let A := {u | (∀ z, gate G p (c-1) z → (G.Adj z r ↔ G.Adj z u)) ∧ LongHoleUp.core G c p S r u}
  have ne : A.Nonempty := by
    refine ⟨r,fun _ _ => Iff.rfl,hr,?_⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  have sc : A ⊆ S := fun _ w => w.2.1
  have cycle (u) (au : u∈A) :=
    LongHoleUp.center h (rm.outside au.2.1) (au.2.2 h).1 (au.2.2 h).2
  have nearx (y) (cy : LongHoleUp.core G c p S r y) : G.Adj y x := by
    have f := LongHoleUp.center h (rm.outside cy.1) (cy.2 h).1 (cy.2 h).2
    exact (LongHolePlain.fill pc np f.reverse (fun i _ => s (c-i) (by omega)) xb.symm).symm
  have inside (u) (au : u∈A) (y) (cy : LongHoleUp.core G c p S r y) (yu : ¬G.Adj y u) :
      y∈A := by
    refine ⟨?_,cy⟩
    intro z gz
    constructor
    · intro zr
      obtain ⟨w,f⟩ := LongHoleFront.cycle pc hh un bs rm hr k gz zr
      exact (cy.2 f).1.symm
    intro zy
    by_contra zr
    have zu : ¬G.Adj z u := fun e => zr ((au.1 z gz).mpr e)
    exact yu (long_hole_unblocked_core_front_boundary pc hh un np bs rm hr k au.2 cy (t.sub xt)
      xr (nearx y cy) gz zy zr zu)
  have enter {v y} (hv : v∈S) (yv : G.Adj y v) (rest : LongHoleStock.tail G p c y)
      (out : y∉S) : gate G p (c-1) y := by
    refine ⟨?_,rest⟩
    by_contra miss
    apply out
    apply rm.closed _ hv _ _ yv.symm
    intro i hi
    by_cases zero : i=0
    · subst i
      exact fun e => miss (e.resolve_left (fun eq => rm.outside hv 0 hi (.inr (eq ▸ yv.symm))))
    exact rest _ (by omega) hi
  have stb : LongHoleStock.Stable G p c A := by
    refine ⟨fun _ w => rm.outside (sc w),?_⟩
    intro i j y hi hj yi yj rest
    rcases yi with eq|edge
    · exact eq.symm ▸ hi
    have hy : y∈S := by
      by_contra out
      have gy := enter (sc hi) edge rest out
      exact yj ((hj.1 y gy).mp ((hi.1 y gy).mpr edge))
    apply inside j hj y _ yj
    refine ⟨hy,?_⟩
    intro K g w f
    exact (LongHoleFront.moduleStep pc np rm f ⟨hi.2.1,hi.2.2 f⟩ ⟨hj.2.1,hj.2.2 f⟩
      hy edge yj).2
  by_contra no
  apply long_hole_unblocked_core_growth pc hh un np bs sc rm.path stb ne cycle
  intro u au
  obtain ⟨y,yx,yu,rest,ly⟩ := LongHoleStock.push pc (cycle u au) pj l (nearx u au.2).symm
  have miss : ¬G.Adj y u := fun e => yu (.inr e)
  have hy : y∈S := by
    by_contra out
    have gy := enter (t.sub xt) yx rest out
    exact no ⟨u,y,au.2,au.1,gy,yx,fun yr => miss ((au.1 y gy).mp yr),ly⟩
  have ya : G.Adj y a := by
    by_contra notA
    have sy := extendSafe (a:=a) pc (rm.outside hy) (fun e => notA (e.resolve_left (fun eq =>
      rm.outside hy 0 (by omega) (.inr (eq.symm ▸ ga.1)))))
    have yt := t.room.closed _ xt _ sy yx.symm
    have guard := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
      (reverseRoom t.room) t.conn (endGate h.last h.miss) xt xb.symm wins).2 y yt
    exact LongHoleStock.pivot pc (cycle u au).link ly guard
  have yb : G.Adj y b := by
    by_contra notB
    exact miss (LongHolePlain.pull pc np (cycle u au) (rm.outside hy) ya (fun e =>
      notB (e.resolve_left (fun eq => miss (eq.symm ▸ (cycle u au).link.symm)))))
  have cy := long_hole_unblocked_core_closed_under_misses pc hh un np rm hr k
    h (t.sub xt) s xr ⟨hy,ya,yb⟩ yx.symm au.2 miss
  exact ⟨y,inside u au y cy miss,ly⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_opening_forces_exit

Topic: graphs   Node: c0b0592b3f28

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let P be an induced path of c sites with a full loser r in a region S off its closed neighborhood. The core consists of vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Take S minimum and a pair a,b closed by r, with a the first gate. Let x be a neighbor of r inside a branch T of S off the closed neighborhood of a,P. Suppose x loses there against that path with one vacancy but the original full line P wins throughout T. Let R be any subset of S containing x and r. Assume that every vertex of S outside R touching R is adjacent to each core member inside R. Some private gate at the first end of P touches R and misses r.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 3000000

theorem long_hole_unblocked_opening_forces_exit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c j : ℕ} {p : ℕ → V} {S H R T : Set V} {x r a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈R) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r) (l : LongHoleRoom.bad G (LongHolePair.front a p) x c j)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c)
    (rs : R ⊆ S) (hx : x∈R)
    (bar : ∀ ⦃v w u⦄, v∈R → w∈S → w∉R → G.Adj v w →
      u∈R → LongHoleUp.core G c p S r u → G.Adj w u) :
    ∃ g z, z∈R ∧ G.Adj g z ∧ ¬G.Adj g r ∧ LongHoleRoom.gate G p (c-1) g := by
  by_contra no
  have sm : LongHoleUp.covers G c p R r := by
    rintro g gg ⟨z,hz,gz⟩
    exact Classical.byContradiction fun e => no ⟨g,z,hz,gz,e,gg⟩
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

  let A := {u | u∈R ∧ LongHoleUp.core G c p S r u}
  have ne : A.Nonempty := by
    refine ⟨r,hr,rs hr,?_⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  have ar : A ⊆ R := fun _ u => u.1
  have seen (u) (au : u∈A) (g) (eg : g∈LongHoleStock.exits G p c R) : G.Adj g u := by
    obtain ⟨out,rest,v,hv,vg⟩ := eg
    by_cases gs : g∈S
    · exact bar hv gs out vg au.1 au.2
    have g0 : G.Adj g (p 0) := by
      by_contra miss
      apply gs
      apply rm.closed _ (rs hv) _ _ vg
      intro i hi
      by_cases zero : i=0
      · subst i
        exact fun e => miss (e.resolve_left (fun eq => rm.outside (rs hv) 0 hi (.inr (eq ▸ vg))))
      exact rest _ (by omega) hi
    have gg : gate G p (c-1) g := ⟨g0,rest⟩
    obtain ⟨b',f⟩ := LongHoleFront.cycle pc hh un bs rm (rs hr) k gg (sm g gg ⟨v,hv,vg.symm⟩)
    exact (au.2.2 f).1.symm
  have keep (u) (au : u∈A) (v) (hv : v∈R) (w) (vw : G.Adj v w) (wu : ¬G.Adj w u)
      (rest : LongHoleStock.tail G p c w) : w∈R := by
    by_contra out
    exact wu (seen u au w ⟨out,rest,v,hv,vw⟩)
  have stb : LongHoleStock.Stable G p c A := by
    refine ⟨fun _ w => rm.outside (rs w.1),?_⟩
    intro i j t hi hj ti tj rest
    rcases ti with eq|edge
    · exact eq.symm ▸ hi
    have tr := keep j hj i hi.1 t edge.symm tj rest
    refine ⟨tr,rs tr,?_⟩
    intro K g w f
    have ct := LongHoleFront.moduleStep pc np rm f ⟨hi.2.1,hi.2.2 f⟩ ⟨hj.2.1,hj.2.2 f⟩
      (rs tr) edge tj
    exact ct.2
  have cycle (u) (au : u∈A) :=
    LongHoleUp.center h (rm.outside au.2.1) (au.2.2 h).1 (au.2.2 h).2
  have reply (u) (au : u∈A) :
      ∃ y∈A, bad G (front u (fun i => p (i+1))) y c c := by
    have xu := LongHolePlain.fill pc np (cycle u au).reverse (fun i _ => s (c-i) (by omega)) xb.symm
    obtain ⟨y,yx,yu,rest,ly⟩ := LongHoleStock.push pc (cycle u au) pj l xu
    have miss : ¬G.Adj y u := fun e => yu (.inr e)
    have yr := keep u au x hx y yx.symm miss rest
    have hy := rs yr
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
    exact ⟨y,⟨yr,long_hole_unblocked_core_closed_under_misses pc hh un np rm (rs hr) k
      h (rs hx) s xr ⟨hy,ya,yb⟩ yx.symm au.2 miss⟩,ly⟩
  obtain ⟨u,au,g,eg,miss⟩ :=
    long_hole_unblocked_growth_forces_exit pc hh un np bs rs ar rm.path ga
      (fun _ hv => rm.outside (rs hv)) stb ne cycle hx pj l reply
  exact miss (seen u au g eg)

import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedCommonCapCenters
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_new_gate_excludes_full_losses

Topic: graphs   Node: f299428c8aee

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Fix an induced path P on c sites, numbered 1 to c. Let S be a minimum full losing region off its closed neighborhood. Let r be a full loser in S for P. The core consists of all vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Let r close the pair a,b with a at the first site, and let a neighbor x of r lie in a branch T off a,P within S. Suppose the original full line P wins throughout T. Suppose x closes a first gate g missed by r with a rear gate e. No full P-loser in S sees g. Moreover any point of S seeing g but missing e belongs to T along with all its neighbors in S.
-/

namespace LongHoleSide
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S T H K : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 2000000


omit [Fintype V] [DecidableRel G.Adj] in
theorem turn (pc : 3≤c) (rm : Room G p S (c-1)) (hr : r∈S)
    (f : Rim G c K (front e (LongHoleRoom.back p (c-1))) r d) :
    Rim G c (sites (front d p) r e c) (front d p) r e := by
  have de := LongHoleLock.flipRim pc (reverseRoom rm) hr f
  have eq (i) (hi : i ≤ c) : front d
      (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) i = front d p i := by
    rcases i with _|i
    · rfl
    change p (c-1-(c-1-i)) = p i
    rw [Nat.sub_sub_self (show i≤c-1 by omega)]
  have gd := LongHoleTight.backGate pc (entrance pc de)
  refine ⟨pushPath pc rm.path gd,internal pc rm hr f.link,?_,?_,f.first.1,fun _ => Iff.rfl⟩
  · rw [← eq c le_rfl]
    exact de.last
  intro i hi
  rw [← eq i hi.le]
  exact de.miss i hi

theorem opposite (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (hx : x∈S) (xr : G.Adj x r) (gr : ¬G.Adj g r)
    (f : Rim G c K (front g p) x e) :
    ∃ d, Rim G c (sites (front d p) r e c) (front d p) r e ∧
      ¬G.Adj x d ∧ G.Adj g d ∧ (∀ z∈S, G.Adj g z → ¬G.Adj z d) := by
  have sr := safeAdd pc rm hr (entrance pc f) (fun w => gr w.symm)
  have re := LongHolePlain.fill pc np f sr xr
  have fe := LongHoleLock.flipRim pc rm hx f
  have rp := reverseRoom rm
  have ge := entrance pc fe
  have kr := LongHoleSquare.turn k
  obtain ⟨d,v⟩ := LongHoleFront.cycle pc hh un bs rp hr kr ge re.symm
  have h := LongHoleSide.turn pc rm hr v
  obtain ⟨t,j,tr,st,_,_⟩ := fromFull pc un rp.path ge (rp.outside hr) kr
  have edge := tr.resolve_left (fun eq => st 0 (by omega) (.inr (eq.symm ▸ re)))
  have td := LongHolePlain.fill pc np v st edge.symm
  have tre := internal pc rp hr re
  have tg : ¬G.Adj g t := fun gt => gr (LongHoleCross.through pc hh fe.path st
    tre edge.symm gt fe.last fe.miss).symm
  have avoid (z) (hz : z∈S) (gz : G.Adj g z) (ze : G.Adj z e) : ¬G.Adj z d := by
    intro zd
    have fd := LongHoleUp.center v (rp.outside hz) ze zd
    have fg := LongHoleUp.center fe (rp.outside hz) ze gz.symm
    have tz := LongHolePlain.fill pc np fd.reverse (fun i _ => st (c-i) (by omega)) td.symm
    exact tg (LongHolePlain.fill pc np fg st tz.symm).symm
  refine ⟨d,h,avoid x hx f.first.1.symm f.link,?_,?_⟩
  · have one : p 0 ∈ sites (front d p) r e c :=
      (h.sites _).mpr (.inr (.inr ⟨1,by omega,rfl⟩))
    have gg := entrance pc f
    obtain ⟨z,hz,ne,gz⟩ := LongHolePlain.second pc np h (p 0) one gg.1
    rcases (h.sites z).mp hz with eq|eq|⟨i,hi,rfl⟩
    · exact (gr (eq ▸ gz)).elim
    · exact (f.miss 0 (by omega) (.inr (show G.Adj e g from eq ▸ gz.symm))).elim
    obtain _|i := i
    · exact gz
    cases i with
    | zero => exact (ne rfl).elim
    | succ i => exact (gg.2 (i+1) (by omega) (by omega) (.inr gz)).elim
  intro z hz gz zd
  by_cases ze : G.Adj z e
  · exact avoid z hz gz ze zd
  have sz := safeAdd pc rp hz ge ze
  have zr := LongHolePlain.fill pc np v.reverse (fun i _ => sz (c-i) (by omega)) zd.symm
  exact gr (LongHoleCross.through pc hh fe.path sz tre zr.symm gz fe.last fe.miss).symm

end LongHoleSide

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2300000

theorem long_hole_unblocked_new_gate_excludes_full_losses {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S T H K : Set V} {r x a b g e : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c)
    (gr : ¬G.Adj g r)
    (f : LongHoleCircuit.Rim G c K (LongHolePair.front g p) x e) :
    (∀ w∈S, LongHoleRoom.bad G p w c c → ¬G.Adj g w) ∧
    (∀ y∈S, G.Adj g y → ¬G.Adj y e → y∈T ∧ ∀ z∈S, G.Adj y z → z∈T) := by
  have rm := t.parent
  obtain ⟨d,v,xd,_,avoid⟩ := LongHoleSide.opposite pc hh un np bs rm hr k (t.sub xt) xr gr f
  obtain ⟨eq,room⟩ := long_hole_unblocked_common_cap_centers pc hh un np hr k h v t xt xr xd
  have fe := LongHoleLock.flipRim pc rm (t.sub xt) f
  have rp := reverseRoom rm
  have ge := entrance pc fe
  have step (y) (hy : y∈S) (gy : G.Adj g y) (ye : ¬G.Adj y e) :
      y∈T ∧ ∀ z∈S, G.Adj y z → z∈T := by
    have sy := safeAdd pc rp hy ge ye
    have yx := LongHolePlain.fill pc np fe.reverse (fun i _ => sy (c-i) (by omega)) gy
    have yt := room.closed _ xt _ (safeAdd pc rm hy (entrance pc v) (avoid y hy gy)) yx.symm
    refine ⟨yt,?_⟩
    intro z hz yz
    by_contra out
    have xb := LongHolePlain.fill pc np h (t.room.outside xt) xr.symm
    have dq : rearDoor G c p a b := ⟨h.last,h.miss⟩
    obtain ⟨az,bz⟩ := LongHoleFork.wall pc hh t dq xt xb.symm yt hz yz.symm out
    have cz : z∈centers G S a b := ⟨hz,az.symm,bz.symm⟩
    rw [eq] at cz
    have zg := LongHoleCross.through pc hh fe.path sy (internal pc rp hz cz.2.2)
      yz.symm gy fe.last fe.miss
    exact avoid z hz zg.symm cz.2.1
  refine ⟨?_,step⟩
  intro w hw l gw
  by_cases we : G.Adj w e
  · obtain ⟨y,j,yw,sy,_,_⟩ := fromFull pc un rp.path ge (rp.outside hw) (LongHoleSquare.turn l)
    have wy := (yw.resolve_left (fun eq => sy 0 (by omega) (.inr (eq.symm ▸ we)))).symm
    have hy := rp.closed _ hw _ (dropSafe pc sy) wy
    have gy := (LongHolePlain.fill pc np (LongHoleUp.center fe (rp.outside hw) we gw.symm) sy wy).symm
    exact guardT w ((step y hy gy (fun ye => sy 0 (by omega) (.inr ye))).2 w hw wy.symm) l
  exact guardT w (step w hw gw we).1 l

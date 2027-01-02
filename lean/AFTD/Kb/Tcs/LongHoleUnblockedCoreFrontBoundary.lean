import AFTD.Prelude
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
# long_hole_unblocked_core_front_boundary

Topic: graphs   Node: 0e42a757a04e

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Fix an induced path P on c sites, numbered 1 to c. Let S be a minimum full losing region off its closed neighborhood. Let r be a full loser in S for P. The core consists of all vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Take core members y,u and a common neighbor x of r and y in S. If a first gate g sees y and misses r,u then y is adjacent to u.
-/

namespace LongHoleArc
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S H : Set V} {x y a b r u g : V}
set_option maxHeartbeats 1800000

theorem arc (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (bs : base G c S) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (hx : x∈S) (rx : near G r x)
    (hy : y∈S) (yx : G.Adj y x) (gy : G.Adj g y)
    (gr : ¬G.Adj g r) (gx : ¬G.Adj g x) (gg : gate G p (c-1) g) :
    ∃ b, Rim G c (sites (front g p) y b c) (front g p) y b ∧ G.Adj x b := by
  have sr := extendSafe (a:=g) pc (rm.outside hr) (fun e => gr
    ((flip e).resolve_left (fun eq => rm.outside hr 0 (by omega) (.inr (eq ▸ gg.1)))))
  have l : bad G (front g p) r c 0 := by
    have eq : LongHoleRoom.roster c 0 (front g p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨T,rt,t⟩ := getBranch pc rm gg hy gy hr sr (Nat.zero_le c) l
  obtain ⟨b,w,bq,hw,bw⟩ := LongHoleFork.opposite pc bs t
  have sx := extendSafe (a:=g) pc (rm.outside hx) (fun e => gx
    ((flip e).resolve_left (fun eq => rm.outside hx 0 (by omega) (.inr (eq ▸ gg.1)))))
  have xt : x∈T := rx.elim (fun eq => eq ▸ rt) (fun e => t.room.closed _ rt _ sx e)
  have out : y∉T := fun f => t.room.outside f 0 (by omega) (.inr gy.symm)
  have by' := (LongHoleFork.wall pc hh t bq hw bw xt hy yx out).2
  have gh : gate G (front g p) c y := by
    refine ⟨gy.symm,?_⟩
    rintro (_|i) hi hc
    · omega
    exact rm.outside hy i (by omega)
  have rim : Rim G c (sites (front g p) y b c) (front g p) y b :=
    ⟨t.room.path,gh,bq.1,bq.2,by'.symm,fun _ => Iff.rfl⟩
  exact ⟨b,rim,LongHolePlain.fill pc np rim sx yx⟩

end LongHoleArc

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleArc
set_option maxHeartbeats 2100000

theorem long_hole_unblocked_core_front_boundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S : Set V} {r x y u g : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (hu : LongHoleUp.core G c p S r u) (hy : LongHoleUp.core G c p S r y)
    (hx : x∈S) (xr : G.Adj x r) (yx : G.Adj y x)
    (gg : LongHoleRoom.gate G p (c-1) g) (gy : G.Adj g y) (gr : ¬G.Adj g r)
    (gu : ¬G.Adj g u) : G.Adj y u := by
  have sr := extendSafe (a:=g) pc (rm.outside hu.1) (fun e => gu
    ((flip e).resolve_left (fun eq => rm.outside hu.1 0 (by omega) (.inr (eq ▸ gg.1)))))
  have rear (b) (gb : gate G (LongHoleRoom.back p (c-1)) (c-1) b) (br : G.Adj r b) :
      G.Adj u b ∧ G.Adj y b := by
    obtain ⟨a,f⟩ := LongHoleFront.cycle pc hh un bs (reverseRoom rm) hr (LongHoleSquare.turn k)
      gb br.symm
    exact ⟨((LongHoleTight.coreBack pc rm hr hu).2 f).1,((LongHoleTight.coreBack pc rm hr hy).2 f).1⟩
  by_cases gx : G.Adj g x
  · obtain ⟨b,f,rb⟩ := arc pc hh np bs rm hr k hr (.inl rfl) hx xr gx gr gr gg
    have d : rearDoor G c p g b := ⟨f.last,f.miss⟩
    obtain ⟨ub,yb⟩ := rear b (d.gateBack pc) rb
    have h := LongHoleUp.center f (rm.outside hy.1) gy.symm yb
    exact (LongHolePlain.fill pc np h.reverse (fun i _ => sr (c-i) (by omega)) ub.symm).symm
  obtain ⟨b,f,xb⟩ := arc pc hh np bs rm hr k hx (.inr xr.symm) hy.1 yx gy gr gx gg
  have d : rearDoor G c p g b := ⟨f.last,f.miss⟩
  have gb := d.gateBack pc
  by_cases br : G.Adj b r
  · have ub := (rear b gb br.symm).1
    exact (LongHolePlain.fill pc np f.reverse (fun i _ => sr (c-i) (by omega)) ub.symm).symm
  have rp := reverseRoom rm
  obtain ⟨a,h,ra⟩ := arc pc hh np bs rp hr (LongHoleSquare.turn k) hr (.inl rfl)
    hx xr xb.symm br br gb
  have fd : rearDoor G c (LongHoleRoom.back p (c-1)) b a := ⟨h.last,h.miss⟩
  obtain ⟨z,v⟩ := LongHoleFront.cycle pc hh un bs rm hr k
    (LongHoleTight.backGate pc (fd.gateBack pc)) ra.symm
  have ya := (hy.2 v).1
  have ua := (hu.2 v).1
  have h' := LongHoleUp.center h (rp.outside hy.1) f.link ya
  by_cases bu : G.Adj b u
  · exact (LongHolePlain.fill pc np f.reverse (fun i _ => sr (c-i) (by omega)) bu).symm
  have su := extendSafe (a:=b) pc (rp.outside hu.1) (fun e => bu
    ((flip e).resolve_left (fun eq => rp.outside hu.1 0 (by omega) (.inr (eq ▸ gb.1)))))
  exact (LongHolePlain.fill pc np h'.reverse (fun i _ => su (c-i) (by omega)) ua.symm).symm

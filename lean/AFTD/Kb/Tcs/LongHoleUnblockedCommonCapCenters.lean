import AFTD.Prelude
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
# long_hole_unblocked_common_cap_centers

Topic: graphs   Node: 779ddeb863f2

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Let P be an induced path of c sites with a full loser r in a region S off the closed neighborhood of P. Suppose r closes two end pairs a,b and d,e into maximum holes. A branch T off a,P in S contains a neighbor x of r missing d. The sets closing these two pairs in S are identical, and T is also a region off d,P.
-/

namespace LongHoleShared
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S T H K : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem safeAdd (pc : 3≤c) (rm : Room G p S (c-1)) (hx : x∈S)
    (ga : gate G p (c-1) a) (xa : ¬G.Adj x a) : x∈safe G (front a p) c :=
  extendSafe pc (rm.outside hx) (fun m => xa (m.resolve_left (fun eq =>
    rm.outside hx 0 (by omega) (.inr (eq.symm ▸ ga.1)))))

omit [Fintype V] [DecidableRel G.Adj] in
theorem entrance (pc : 3≤c) (h : Rim G c H (front a p) r b) :
    gate G p (c-1) a := by
  refine ⟨h.path.edge 0 (by omega),?_⟩
  intro i lo hi
  exact h.path.far 0 (i+1) (by omega) (by omega)

omit [Fintype V] [DecidableRel G.Adj] in
theorem internal (pc : 3≤c) (rm : Room G p S (c-1)) (hx : x∈S)
    (xa : G.Adj x a) : gate G (front a p) c x := by
  refine ⟨xa,?_⟩
  rintro (_|i) lo hi
  · omega
  exact rm.outside hx i (by omega)

omit [DecidableRel G.Adj] in
theorem join (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (rm : Room G p S (c-1))
    (h : Rim G c H (front a p) r b)
    (hx : x∈S) (xa : G.Adj x a) (xb : ¬G.Adj x b)
    (sy : y∈safe G (front a p) c) (yb : G.Adj y b)
    (hu : u∈S) (xu : G.Adj x u) (yu : G.Adj y u) : G.Adj u a := by
  by_contra no
  obtain ⟨R,yr,sub,cl,conn⟩ := HolePacking.region sy G
  have ur := cl _ yr _ (safeAdd pc rm hu (entrance pc h) no) yu
  exact xb (LongHoleRoom.cross pc hh h.path (internal pc rm hx xa)
    ur xu sub conn yr yb h.last h.miss)

theorem sub (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (h : Rim G c H (front a p) r b) (f : Rim G c K (front d p) r e)
    (hx : x∈S) (xr : G.Adj x r) (xa : ¬G.Adj x a) (xd : ¬G.Adj x d) :
    centers G S a b ⊆ centers G S d e := by
  have sx := safeAdd pc rm hx (entrance pc h) xa
  have xb := LongHolePlain.fill pc np h sx xr.symm
  have sd := safeAdd pc rm hx (entrance pc f) xd
  have xe := LongHolePlain.fill pc np f sd xr.symm
  have q := LongHoleLock.flipRim pc rm hr f
  have rp := reverseRoom rm
  obtain ⟨t,j,tr,st,_,_⟩ := fromFull pc un rp.path (entrance pc q)
    (rp.outside hr) (LongHoleSquare.turn k)
  have edge := tr.resolve_left (fun eq => st 0 (by omega) (.inr (eq.symm ▸ q.first.1)))
  have ts := rp.closed _ hr _ (dropSafe pc st) edge.symm
  have td := LongHolePlain.fill pc np q st edge.symm
  have xt : ¬G.Adj x t := fun w => xd (LongHoleCross.through pc hh q.path st
    (internal pc rp hx xe) w td.symm q.last q.miss)
  rintro y cy
  have xy := LongHolePlain.fill pc np
    (LongHoleUp.center h (rm.outside cy.1) cy.2.1 cy.2.2).reverse
    (fun i _ => sx (c-i) (by omega)) xb.symm
  have ty : G.Adj t y := by
    by_contra no
    have m := LongHoleFront.moduleStep pc np rm h ⟨hr,h.first.1,h.link⟩ cy ts edge no
    exact xt (LongHolePlain.fill pc np (LongHoleUp.center h (rm.outside ts) m.2.1 m.2.2).reverse
      (fun i _ => sx (c-i) (by omega)) xb.symm)
  refine ⟨cy.1,?_,join pc hh rp q hx xe xd st td cy.1 xy ty⟩
  exact join pc hh rm f ts td (fun te => st 0 (by omega) (.inr te)) sd xe cy.1 ty xy

end LongHoleShared

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_common_cap_centers {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S T H K : Set V} {r x a b d e : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (f : LongHoleCircuit.Rim G c K (LongHolePair.front d p) r e)
    (t : LongHoleFork.Branch G c S T p a) (xt : x∈T) (xr : G.Adj x r) (xd : ¬G.Adj x d) :
    LongHoleStock.centers G S a b = LongHoleStock.centers G S d e ∧
      LongHoleRoom.Room G (LongHolePair.front d p) T c := by
  have rm := t.parent
  have hx := t.sub xt
  have xa : ¬G.Adj x a := fun e => t.room.outside xt 0 (by omega) (.inr e)
  have eq := Set.Subset.antisymm (LongHoleShared.sub pc hh un np rm hr k h f hx xr xa xd)
    (LongHoleShared.sub pc hh un np rm hr k f h hx xr xd xa)
  refine ⟨eq, f.path,?_,?_⟩
  · have sx := safeAdd pc rm hx (entrance pc f) xd
    have xe := LongHolePlain.fill pc np f sx xr.symm
    obtain ⟨D,dx,sub,cl,conn⟩ := HolePacking.region sx G
    have cut : HolePacking.sealed G T D := by
      intro u hu v hv uv
      apply cl _ hu _ _ uv
      apply safeAdd pc rm (t.sub hv) (entrance pc f)
      intro vd
      have ve := LongHoleRoom.cross pc hh f.path (internal pc rm (t.sub hv) vd) hu
        uv.symm sub conn dx xe f.last f.miss
      have vc : v∈centers G S d e := ⟨t.sub hv,vd,ve⟩
      rw [← eq] at vc
      exact t.room.outside hv 0 (by omega) (.inr vc.2.1)
    exact (LongHoleSquare.sealSubset cut Set.Subset.rfl t.conn xt dx).trans sub
  intro u hu v sv uv
  have vs := rm.closed _ (t.sub hu) _ (dropSafe pc sv) uv
  by_contra out
  have xb := LongHolePlain.fill pc np h (t.room.outside xt) xr.symm
  have d : rearDoor G c p a b := ⟨h.last,h.miss⟩
  obtain ⟨av,bv⟩ := LongHoleFork.wall pc hh t d xt xb.symm hu vs uv.symm out
  have vc : v∈centers G S a b := ⟨vs,av.symm,bv.symm⟩
  rw [eq] at vc
  exact sv 0 (by omega) (.inr vc.2.1)

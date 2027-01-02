import AFTD.Prelude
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
# long_hole_unblocked_core_closed_under_misses

Topic: graphs   Node: bfde8178294a

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let P be an induced path of c sites with a full loser r in a region S off its closed neighborhood. The core consists of vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Fix one such pair a,b. Let x in S miss a and be adjacent to r and another vertex y in S that closes this pair. If y misses a member of the core then y belongs to the core.
-/

namespace LongHoleLock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleFront
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S H K : Set V} {x y u v a b r z g w : V}
set_option maxHeartbeats 1500000

omit [Fintype V] [DecidableRel G.Adj] in
theorem flipRim (pc : 3≤c) (rm : Room G p S (c-1)) (hr : r∈S)
    (h : Rim G c H (front a p) r b) :
    Rim G c (sites (front b (LongHoleRoom.back p (c-1))) r a c)
      (front b (LongHoleRoom.back p (c-1))) r a := by
  have gb : gate G (LongHoleRoom.back p (c-1)) (c-1) b := by
    refine ⟨?_,?_⟩
    · have e := h.last
      rw [show c=(c-1)+1 by omega] at e
      change G.Adj b (p (c-1)) at e
      simpa only [LongHoleRoom.back,Nat.sub_zero] using e
    intro i lo hi
    exact h.miss (c-1-i+1) (by omega)
  refine ⟨pushPath pc (reverseRoom rm).path gb,⟨h.link,?_⟩,?_,?_,h.first.1,fun _ => Iff.rfl⟩
  · rintro (_|i) lo hi
    · omega
    exact (reverseRoom rm).outside hr i (by omega)
  · rw [show c=c-1+1 by omega]
    change G.Adj a (p (c-1+1-1-(c-1)))
    rw [show c-1+1-1-(c-1)=0 by omega]
    exact h.path.edge 0 (by omega)
  rintro (_|i) hi
  · exact fun e => h.miss 0 (by omega) (flip e)
  exact h.path.far 0 (c-1-i+1) (by omega) (by omega)

omit [DecidableRel G.Adj] in
theorem oneSide (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (hr : r∈S) (l : bad G p r c c)
    (h : Rim G c H (front a p) r b)
    (hx : x∈S) (hy : y∈S) (xy : G.Adj x y)
    (xa : G.Adj x a) (xb : ¬G.Adj x b) (ya : ¬G.Adj y a)
    (keep : ∀ t∈S, G.Adj t r → ¬G.Adj t y → G.Adj x t) : False := by
  have ga : gate G p (c-1) a := by
    refine ⟨h.path.edge 0 (by omega),?_⟩
    intro i lo hi
    exact h.path.far 0 (i+1) (by omega) (by omega)
  obtain ⟨t,j,e,s,_,_⟩ := fromFull pc un rm.path ga (rm.outside hr) l
  have tr := e.resolve_left (fun eq => s 0 (by omega) (.inr (eq.symm ▸ h.first.1)))
  have ts := rm.closed _ hr _ (dropSafe pc s) tr.symm
  have tb := LongHolePlain.fill pc np h s tr.symm
  have gx : gate G (front a p) c x := by
    refine ⟨xa,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hx i (by omega)
  obtain ⟨D,ht,sub,cl,conn⟩ := HolePacking.region s G
  have miss : ¬G.Adj x t := fun xt =>
    xb (LongHoleRoom.cross pc hh h.path gx ht xt sub conn ht tb h.last h.miss)
  have ty : G.Adj t y := Classical.byContradiction fun no => miss (keep t ts tr no)
  have sy := extendSafe (a:=a) pc (rm.outside hy) (fun e => ya (e.resolve_left (fun eq =>
    rm.outside hy 0 (by omega) (.inr (eq.symm ▸ ga.1)))))
  exact xb (LongHoleRoom.cross pc hh h.path gx (cl _ ht _ sy ty) xy sub conn ht tb h.last h.miss)

theorem together (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (hr : r∈S) (l : bad G p r c c)
    (h : Rim G c H (front a p) r b)
    (hx : x∈S) (sx : x∈safe G (front a p) c) (xr : G.Adj x r)
    (hy : y∈centers G S a b) (xy : G.Adj x y)
    (f : Rim G c K (front g p) r w) : G.Adj y g ∨ G.Adj y w := by
  by_contra! no
  have keep (t) (ht : t∈S) (tr : G.Adj t r) (ty : ¬G.Adj t y) : G.Adj x t := by
    have at' := LongHoleFront.moduleStep pc np rm h ⟨hr,h.first.1,h.link⟩ hy ht tr ty
    have ft := LongHoleUp.center h (rm.outside ht) at'.2.1 at'.2.2
    have xb := LongHolePlain.fill pc np h sx xr.symm
    exact LongHolePlain.fill pc np ft.reverse (fun i _ => sx (c-i) (by omega)) xb.symm
  by_cases xg : G.Adj x g
  · have xw : ¬G.Adj x w := by
      intro e
      have fx := LongHoleUp.center f (rm.outside hx) xg e
      have sy := extendSafe (a:=g) pc (rm.outside hy.1) (fun m => no.1 (m.resolve_left (fun eq =>
        rm.outside hy.1 0 (by omega) (.inr (eq.symm ▸ f.path.edge 0 (by omega))))))
      exact no.2 (LongHolePlain.fill pc np fx sy xy)
    exact oneSide pc hh un np rm hr l f hx hy.1 xy xg xw no.1 keep
  have sx' := extendSafe (a:=g) pc (rm.outside hx) (fun m => xg (m.resolve_left (fun eq =>
    rm.outside hx 0 (by omega) (.inr (eq.symm ▸ f.path.edge 0 (by omega))))))
  have xw := LongHolePlain.fill pc np f sx' xr.symm
  exact oneSide pc hh un np (reverseRoom rm) hr (LongHoleSquare.turn l)
    (flipRim pc rm hr f) hx hy.1 xy xw xg no.2 keep

end LongHoleLock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 1600000

theorem long_hole_unblocked_core_closed_under_misses {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {S H : Set V} {x y r u a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (l : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (hx : x∈S) (sx : x∈LongHoleRoom.safe G (LongHolePair.front a p) c) (xr : G.Adj x r)
    (hy : y∈LongHoleStock.centers G S a b) (xy : G.Adj x y)
    (hu : LongHoleUp.core G c p S r u) (yu : ¬G.Adj y u) :
    LongHoleUp.core G c p S r y := by
  refine ⟨hy.1,?_⟩
  intro K g w f
  have fu := LongHoleUp.center f (rm.outside hu.1) (hu.2 f).1 (hu.2 f).2
  have yg : G.Adj y g := by
    by_contra no
    have yw := (LongHoleLock.together pc hh un np rm hr l h hx sx xr hy xy f).resolve_left no
    have sy := extendSafe (a:=g) pc (rm.outside hy.1) (fun e => no (e.resolve_left (fun eq =>
      rm.outside hy.1 0 (by omega) (.inr (eq.symm ▸ f.path.edge 0 (by omega))))))
    exact yu (LongHolePlain.fill pc np fu.reverse (fun i _ => sy (c-i) (by omega)) yw.symm)
  refine ⟨yg,?_⟩
  by_contra no
  exact yu (LongHolePlain.pull pc np fu (rm.outside hy.1) yg (fun e => no (e.resolve_left
    (fun eq => yu (eq.symm ▸ fu.link.symm)))))

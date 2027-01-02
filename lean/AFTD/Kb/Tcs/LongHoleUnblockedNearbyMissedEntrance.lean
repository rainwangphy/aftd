import AFTD.Prelude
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
# long_hole_unblocked_nearby_missed_entrance

Topic: graphs   Node: b78371baf16c

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. Let S be a minimum full losing region off an induced path P on c sites with a full loss at r in S. A first or last gate sees just the corresponding end of the path. Suppose a,P,b,r form an induced (c+3)-cycle. A first gate g missed by r touches some neighbor of r in S. One may choose g so that either g sees a or g misses every full P-loss in S.
-/

namespace LongHoleLocalGain
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S T H K : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 1800000

theorem nested (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (hr : r∈S)
    (h : Rim G c H (front a p) r b) (t : Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r) (hy : y∈T) (ly : bad G p y c c) :
    ∃ g z, gate G p (c-1) g ∧ z∈T ∧ G.Adj z r ∧ G.Adj g z ∧ ¬G.Adj g r ∧ G.Adj g a := by
  have rm := t.parent
  have bq : rearDoor G c p a b := ⟨h.last,h.miss⟩
  have xb := LongHolePlain.fill pc np h (t.room.outside xt) xr.symm
  have rp := reverseRoom rm
  have gb := bq.gateBack pc
  have keep := LongHoleFork.holdBoundary pc hh t bq xt xb.symm
  obtain ⟨v,j,vy,sv,jc,lv⟩ := fromFull pc un rp.path gb (rp.outside (t.sub hy)) (LongHoleSquare.turn ly)
  have vt := vy.elim (fun eq => show v∈T from eq.symm ▸ hy) (fun w => keep _ hy _ sv w.symm)
  obtain ⟨D,vd,bd⟩ := getBranch pc rp gb (t.sub xt) xb.symm (t.sub vt) sv jc lv
  have dt := LongHoleSquare.sealSubset keep bd.room.outside bd.conn vd vt
  obtain ⟨g,w,door,wd,gw⟩ := LongHoleFork.opposite pc bs bd
  have gg := LongHoleTight.backGate pc (a:=g) (p:=p) (door.gateBack pc)
  have gr : ¬G.Adj g r := by
    intro gr
    have f : Rim G c (sites (front b (LongHoleRoom.back p (c-1))) r g c)
        (front b (LongHoleRoom.back p (c-1))) r g :=
      ⟨bd.room.path, internal pc rp hr h.link,door.1,door.2,gr.symm,fun _ => Iff.rfl⟩
    have wr := LongHolePlain.fill pc np f.reverse
      (fun i _ => bd.room.outside wd (c-i) (by omega)) gw
    exact bd.room.outside wd 0 (by omega)
      (.inr (LongHolePlain.fill pc np h (t.room.outside (dt wd)) wr.symm))
  have notx : x∉D := fun xd => bd.room.outside xd 0 (by omega) (.inr xb)
  obtain ⟨u,ud,z,zt,zu,out⟩ : ∃ u∈D, ∃ z∈T, G.Adj z u ∧ z∉D := by
    by_contra no
    have cl : HolePacking.sealed G T D := by
      intro u hu z hz uz
      exact Classical.byContradiction (fun neg => no ⟨u,hu,z,hz,uz.symm,neg⟩)
    exact notx (LongHoleSquare.sealSubset cl Set.Subset.rfl t.conn vt vd xt)
  obtain ⟨bz,gz⟩ := LongHoleFork.wall pc hh bd door wd gw ud (t.sub zt) zu out
  have zr := LongHolePlain.fill pc np h.reverse
    (fun i _ => t.room.outside zt (c-i) (by omega)) bz
  have ha : Rim G c (sites (front b (LongHoleRoom.back p (c-1))) z g c)
      (front b (LongHoleRoom.back p (c-1))) z g :=
    ⟨bd.room.path,internal pc rp (t.sub zt) bz.symm,door.1,door.2,gz.symm,fun _ => Iff.rfl⟩
  have rev := LongHoleLock.flipRim pc rm hr h
  have ga := LongHolePlain.headLink pc np rev.reverse ha.reverse.first gr
  exact ⟨g,z,gg,zt,zr,gz,gr,ga.symm⟩

end LongHoleLocalGain

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_nearby_missed_entrance {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S H : Set V} {r a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b) :
    ∃ g z, LongHoleRoom.gate G p (c-1) g ∧ z∈S ∧ G.Adj z r ∧ G.Adj g z ∧ ¬G.Adj g r ∧
      (G.Adj g a ∨ ∀ w∈S, LongHoleRoom.bad G p w c c → ¬G.Adj g w) := by
  have ga := entrance pc h
  obtain ⟨x,j,v,sx,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xr := v.resolve_left (fun eq => sx 0 (by omega) (.inr (eq.symm ▸ h.first.1)))
  have xs := rm.closed _ hr _ (dropSafe pc sx) xr.symm
  obtain ⟨T,xt,t⟩ := getBranch pc rm ga hr h.first.1.symm xs sx jc l
  by_cases has : ∃ y∈T, bad G p y c c
  · obtain ⟨y,hy,ly⟩ := has
    obtain ⟨g,z,gg,zt,zr,gz,gr,ag⟩ :=
      LongHoleLocalGain.nested pc hh un np bs hr h t xt xr hy ly
    exact ⟨g,z,gg,t.sub zt,zr,gz,gr,.inl ag⟩
  have guardT (y) (hy : y∈T) (ly : bad G p y c c) : False := has ⟨y,hy,ly⟩
  obtain ⟨u,g,_,_,gg,gx,gr,_⟩ := long_hole_unblocked_opening_forces_front_gain
    pc hh un np bs hr k h t xt xr l guardT
  obtain ⟨e,f,_⟩ := LongHoleArc.arc pc hh np bs rm hr k hr (.inl rfl) xs xr gx gr gr gg
  exact ⟨g,x,gg,xs,xr,gx,gr,.inr (long_hole_unblocked_new_gate_excludes_full_losses
    pc hh un np bs hr k h t xt xr guardT gr f).1⟩

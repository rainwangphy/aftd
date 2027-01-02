import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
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

/-!
# long_hole_unblocked_adjacent_missed_gates

Topic: graphs   Node: 205597f3bc6f

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let P have c sites with a full loser r in a connected minimum full losing region S. Let R be a branch of S off the closed neighborhood of b,P for a private gate b at the first site touching S. Suppose r is in R and some private gate a at the other end misses b and sees r. There is a private gate z at that other end that touches R, misses r and sees b.
-/

namespace LongHoleLink
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S H R : Set V} {x y u v a b r z : V}
set_option maxHeartbeats 2200000


theorem protect (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (sm : LongHoleUp.covers G c p R r)
    (hr : r∈S) (h : Rim G c H (front a p) r b)
    {T : Set V} (t : Branch G c S T p a) (tr : T ⊆ R) (xt : x∈T) (xb : G.Adj x b)
    (z : V) (hz : z∈T) : ¬bad G p z c c := by
  intro loss
  have bq : rearDoor G c p a b := ⟨h.last,h.miss⟩
  have gb := bq.gateBack pc
  have rp := reverseRoom t.parent
  obtain ⟨y,j,yz,sy,jc,l⟩ := fromFull pc un rp.path gb (rp.outside (t.sub hz))
    (LongHoleSquare.turn loss)
  have hold := LongHoleFork.holdBoundary pc hh t bq xt xb.symm
  have yt := yz.elim (fun eq => show y∈T from eq.symm ▸ hz) (fun e => hold _ hz _ sy e.symm)
  obtain ⟨U,yu,br⟩ := getBranch pc rp gb (t.sub xt) xb.symm (t.sub yt) sy jc l
  have ut := LongHoleSquare.sealSubset hold br.room.outside br.conn yu yt
  obtain ⟨f,w,q,hw,fw⟩ := LongHoleFork.opposite pc bs br
  have gf : gate G p (c-1) f := by
    have g := q.gateBack pc
    have re (i) (hi : i≤c-1) :
        LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1) i = p i := by
      unfold LongHoleRoom.back
      rw [Nat.sub_sub_self hi]
    refine ⟨by rw [← re 0 (by omega)]; exact g.1,?_⟩
    intro i lo hi
    rw [← re i hi]
    exact g.2 i lo hi
  have fr := sm f gf ⟨w,tr (ut hw),fw⟩
  have gr : gate G (front b (LongHoleRoom.back p (c-1))) c r := by
    refine ⟨h.link,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rp.outside hr i (by omega)
  have rim : Rim G c (sites (front b (LongHoleRoom.back p (c-1))) r f c)
      (front b (LongHoleRoom.back p (c-1))) r f :=
    ⟨br.room.path,gr,q.1,q.2,fr.symm,fun _ => Iff.rfl⟩
  have wr := LongHolePlain.fill pc np rim.reverse
    (fun i _ => br.room.outside hw (c-i) (by omega)) fw
  exact br.room.outside hw 0 (by omega)
    (.inr (LongHolePlain.fill pc np h (t.room.outside (ut hw)) wr.symm))


omit [Fintype V] [DecidableRel G.Adj] in
theorem boundary (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3))
    (t : Branch G c S R p b) (g : rearDoor G c p b a)
    (hr : r∈R) (ar : G.Adj a r)
    (hv : v∈R) (hy : y∈S) (out : y∉R) (yv : G.Adj y v) : G.Adj y r := by
  have gy : gate G (front b p) c y := by
    refine ⟨(LongHoleFork.wall pc hh t g hr ar hv hy yv out).1.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact t.parent.outside hy i (by omega)
  have ay := (LongHoleFork.wall pc hh t g hr ar hv hy yv out).2
  have h : Rim G c (sites (front b p) y a c) (front b p) y a :=
    ⟨t.room.path,gy,g.1,g.2,ay.symm,fun _ => Iff.rfl⟩
  exact (LongHolePlain.fill pc np h.reverse ((reverseRoom t.room).outside hr) ar).symm

theorem localMiss (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (t : Branch G c S R p b) (g : rearDoor G c p b a)
    (hr : r∈R) (ar : G.Adj a r) (l : bad G p r c c) :
    ∃ z v, v∈R ∧ G.Adj z v ∧ ¬G.Adj z r ∧ gate G (LongHoleRoom.back p (c-1)) (c-1) z := by
  let q := LongHoleRoom.back p (c-1)
  by_contra no
  have sm : LongHoleUp.covers G c q R r := by
    rintro z gz ⟨v,hv,zv⟩
    exact Classical.byContradiction fun miss => no ⟨z,v,hv,zv,miss,gz⟩
  have ga := g.gateBack pc
  have rm := reverseRoom t.parent
  have k := LongHoleSquare.turn l
  have keep := LongHoleFork.holdBoundary pc hh t g hr ar
  obtain ⟨x,j,e,s,jc,lx⟩ := fromFull pc un rm.path ga (rm.outside (t.sub hr)) k
  have xr := e.resolve_left (fun eq => s 0 (by omega) (.inr (eq.symm ▸ ar.symm)))
  have hx := keep _ hr _ s xr.symm
  obtain ⟨T,xt,bt⟩ := getBranch pc rm ga (t.sub hr) ar (t.sub hx) s jc lx
  have tr := LongHoleSquare.sealSubset keep bt.room.outside bt.conn xt hx
  obtain ⟨w,h⟩ := LongHoleFront.cycle pc hh un bs rm (t.sub hr) k ga ar
  have xw := LongHolePlain.fill pc np h s xr.symm
  have guard := protect pc hh un np bs sm (t.sub hr) h bt tr xt xw
  apply no
  apply long_hole_unblocked_opening_forces_exit pc hh un np bs hr k h bt xt xr lx guard t.sub hx
  intro v y u hv hy out vy hu cu
  exact boundary pc hh np t g hu (cu.2 h).1.symm hv hy out vy.symm

end LongHoleLink

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 1600000

theorem long_hole_unblocked_adjacent_missed_gates {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {S R : Set V} {a b r : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (t : LongHoleFork.Branch G c S R p b) (g : LongHoleFork.rearDoor G c p b a)
    (hr : r∈R) (ar : G.Adj a r) (l : LongHoleRoom.bad G p r c c) :
    ∃ z v, v∈R ∧ G.Adj z v ∧ ¬G.Adj z r ∧
      LongHoleRoom.gate G (LongHoleRoom.back p (c-1)) (c-1) z ∧ G.Adj z b := by
  obtain ⟨z,v,hv,zv,nz,gz⟩ := LongHoleLink.localMiss pc hh un np bs t g hr ar l
  refine ⟨z,v,hv,zv,nz,gz,?_⟩
  by_contra miss
  have zq : rearDoor G c p b z := by
    constructor
    · rw [show c=c-1+1 by omega]
      change G.Adj z (p (c-1))
      simpa only [LongHoleRoom.back,Nat.sub_zero] using gz.1
    rintro (_|i) hi
    · exact fun e => miss (e.resolve_left (fun eq => t.room.outside hv 0 (by omega)
        (.inr (eq ▸ zv.symm))))
    have f := gz.2 (c-1-i) (by omega) (by omega)
    rwa [LongHoleRoom.back,Nat.sub_sub_self (show i≤c-1 by omega)] at f
  obtain ⟨w,hw,y,hy,yw,out⟩ : ∃ w∈R, ∃ y∈S, G.Adj y w ∧ y∉R := by
    by_contra neg
    have cl : HolePacking.sealed G S R := by
      intro i hi j hj ij
      exact Classical.byContradiction fun e => neg ⟨i,hi,j,hj,ij.symm,e⟩
    exact t.proper (Set.Subset.antisymm t.sub
      (LongHoleSquare.sealSubset cl Set.Subset.rfl cs (t.sub hr) hr))
  have yr := LongHoleLink.boundary pc hh np t g hr ar hw hy out yw
  obtain ⟨by',zy⟩ := LongHoleFork.wall pc hh t zq hv zv hw hy yw out
  have gy : gate G (front b p) c y := by
    refine ⟨by'.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact t.parent.outside hy i (by omega)
  have h : Rim G c (sites (front b p) y z c) (front b p) y z :=
    ⟨t.room.path,gy,zq.1,zq.2,zy.symm,fun _ => Iff.rfl⟩
  exact nz (LongHolePlain.fill pc np h (t.room.outside hr) yr).symm

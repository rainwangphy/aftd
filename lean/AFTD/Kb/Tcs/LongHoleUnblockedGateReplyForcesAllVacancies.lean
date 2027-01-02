import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthWithoutMinimality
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
# long_hole_unblocked_gate_reply_forces_all_vacancies

Topic: graphs   Node: 2757f5645007

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycles longer than c+3, no pendant on a (c+3)-cycle and no stopped full line. Let q consist of the induced path P with sites 1 through c followed by e. A pair d,u closes d,P,e,u to an induced cycle. A vertex t outside the closed neighborhood of q sees u. Write A for the vertices seeing u and just site 1 on q. A reply y to z in A means that y in A defeats cops on z and sites 2 through c. A witness at site i against z sees only site i on the line z,P and defeats the cops occupying this line except i. Call a witness n at c against z supported if it misses u or t, and has a neighbor s clear of z,P defeating the cops on this line with one vacancy. This s must miss every member of A, agree with n on all contacts outside the closed neighborhood of P that see z, and see e exactly when n sees u. For any reply y to z in A and every i from 2 through c, some neighbor of y is a witness at i against z. At c the witness can be chosen supported.
-/

namespace LongHoleExchange
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHolePivot
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {q : ℕ → V} {H : Set V} {d x y u z t n s : V}
set_option maxHeartbeats 1900000

omit [DecidableRel G.Adj] in
theorem contact (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (h : Rim G c H q d u)
    (st : t∈safe G q c) (tu : G.Adj t u)
    (az : z∈pool G q c u) (ay : y∈pool G q c u)
    (sx : x∈safe G q (c-1)) (xy : G.Adj x y) : G.Adj x z := by
  by_cases e : near G x (q c)
  · have xe := lastHit pc h.path (fun i _ hi => sx i hi) e
    have f : Rim G c (sites q y x c) q y x :=
      ⟨h.path,ay.1,xe,fun i hi => sx i (by omega),xy.symm,fun _ => Iff.rfl⟩
    have yt := LongHolePlain.fill pc np (LongHolePivot.hole h ay).reverse
      (fun j _ => st (c-j) (by omega)) tu.symm
    have zt := LongHolePlain.fill pc np (LongHolePivot.hole h az).reverse
      (fun j _ => st (c-j) (by omega)) tu.symm
    have tx := LongHolePlain.fill pc np f st yt.symm
    exact (LongHoleCross.through pc hh h.path st az.1 zt.symm tx.symm xe f.miss).symm
  have off : x∈safe G q c := by
    intro i hi
    rcases hi.lt_or_eq with lt|rfl
    · exact sx i (by omega)
    exact e
  have xu := LongHolePlain.fill pc np (LongHolePivot.hole h ay) off xy.symm
  exact LongHolePlain.fill pc np (LongHolePivot.hole h az).reverse
    (fun j _ => off (c-j) (by omega)) xu.symm

def Hit (G : SimpleGraph V) (q : ℕ → V) (c : ℕ) (z : V) (i : ℕ) (n : V) : Prop :=
  G.Adj n (front z q i) ∧ (∀ j, j≤c → j≠i → ¬near G n (front z q j)) ∧
    bad G (front z q) n c i

def Rear (G : SimpleGraph V) (q : ℕ → V) (c : ℕ) (u t z n : V) : Prop :=
  Hit G q c z c n ∧ (¬G.Adj n u ∨ ¬G.Adj n t) ∧
    ∃ s j, G.Adj n s ∧ s∈safe G (front z q) c ∧ j≤c ∧ bad G (front z q) s c j ∧
      (∀ a∈pool G q c u, ¬G.Adj s a) ∧
      (∀ v∈safe G q (c-1), G.Adj v z → (G.Adj n v ↔ G.Adj s v)) ∧
      (G.Adj s (q c) ↔ G.Adj n u)

theorem pin (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (h : Rim G c H q d u)
    (st : t∈safe G q c) (tu : G.Adj t u) (az : z∈pool G q c u)
    (w : Hit G q c z c n) : Rear G q c u t z n := by
  have he := (LongHolePivot.hole h az).shift pc
  have prior (i) (hi : i<c) := w.2.1 i hi.le hi.ne
  have sn : n∈safe G (front z q) (c-1) := fun i hi => prior i (by omega)
  obtain ⟨s,j,e,ss,jc,l⟩ := LongHoleBeyond.gap pc (fun k => un k.1) he.path sn w.2.2
  have ns := (e.resolve_left (fun eq => ss c le_rfl (.inr (eq.symm ▸ w.1)))).symm
  have sp : s∈safe G q (c-1) := fun i hi => ss (i+1) (by omega)
  have sz : ¬G.Adj s z := fun a => ss 0 (by omega) (.inr a)
  have transfer (v) (sv : v∈safe G q (c-1)) (vz : G.Adj v z) :
      G.Adj n v ↔ G.Adj s v := by
    have gv : gate G (front z q) c v := by
      refine ⟨vz,?_⟩
      rintro (_|i) lo hi
      · omega
      exact sv i (by omega)
    constructor
    · intro nv
      have k : Rim G c (sites (front z q) v n c) (front z q) v n :=
        ⟨he.path,gv,w.1,prior,nv.symm,fun _ => Iff.rfl⟩
      exact LongHolePlain.fill pc np k.reverse (fun i _ => ss (c-i) (by omega)) ns
    intro a
    exact (LongHoleCross.through pc hh he.path ss gv a.symm ns w.1 prior).symm
  have link := transfer u (fun i hi => h.miss i (by omega)) az.2.symm
  have same : G.Adj s (q c) ↔ G.Adj n u := by
    rw [link]
    exact ⟨fun a => LongHolePlain.fill pc np he.reverse
      (fun i _ => ss (c-i) (by omega)) a.symm,
      fun b => LongHolePlain.fill pc np he ss b.symm⟩
  have tz := LongHolePlain.fill pc np (LongHolePivot.hole h az).reverse
    (fun i _ => st (c-i) (by omega)) tu.symm
  refine ⟨w,?_,s,j,ns,ss,jc,l,fun a ha sa =>
    sz (contact pc hh np h st tu az ha sp sa),transfer,same⟩
  by_cases nu : G.Adj n u
  · refine .inr (fun nt => sz ?_)
    have a := (transfer t (fun i hi => st i (by omega)) tz).mp nt
    exact (LongHoleCross.through pc hh h.path st az.1 tz.symm a (same.mpr nu)
      (fun i hi => sp i (by omega))).symm
  exact .inl nu

end LongHoleExchange
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
  LongHolePivot LongHoleExchange
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_gate_reply_forces_all_vacancies {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {H : Set V} {d u t z y : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : LongHoleCircuit.Rim G c H q d u)
    (st : t∈LongHoleRoom.safe G q c) (tu : G.Adj t u)
    (az : z∈LongHolePivot.pool G q c u) (ay : y∈LongHolePivot.pool G q c u)
    (l : LongHoleRoom.bad G (LongHolePair.front z
      (fun i => LongHoleRoom.back q c (i+1))) y c c) :
    ∀ i, 2 ≤ i → i≤c → ∃ n, G.Adj y n ∧ LongHoleExchange.Hit G q c z i n ∧
      (i=c → LongHoleExchange.Rear G q c u t z n) := by
  have path := ((LongHolePivot.hole h az).shift pc).path
  have dep : bad G (front z q) y c 1 := by
    have a := LongHolePivot.turn (q:=LongHoleRoom.back q c) pc z l
    have eq : LongHoleRoom.roster c 1 (front z q) =
        LongHoleRoom.roster c c (front z (fun i => LongHoleRoom.back
          (LongHoleRoom.back q c) c (i+1))) := by
      funext i
      rw [LongHoleRoom.roster,LongHoleRoom.roster,pos,pos,if_pos i.isLt]
      obtain ⟨_|i,hi⟩ := i
      · rfl
      rw [if_neg (by dsimp;omega)]
      change q (i+1)=q (c-(c-(i+1)))
      rw [Nat.sub_sub_self hi.le]
    rwa [bad,eq]
  intro i lo hi
  obtain ⟨n,e,k,off⟩ := align path.walk hi dep
  have ny := e.resolve_left (fun eq => off 1 (by omega) (by omega)
    (.inr (eq.symm ▸ ay.1.1)))
  have first : ¬G.Adj n z := fun a => off 0 (by omega) (by omega) (.inr a)
  have adj : G.Adj n (front z q i) := by
    by_contra no
    apply first
    apply LongHoleExchange.contact pc hh np h st tu az ay _ ny
    intro j hj
    by_cases d : j+1=i
    · rw [← d] at no
      have jpos : 1≤j := by omega
      exact fun t => no (t.resolve_left (fun eq => ay.1.2 j jpos (by omega) (.inr (eq ▸ ny.symm))))
    exact off (j+1) (by omega) d
  have hit : LongHoleExchange.Hit G q c z i n := ⟨adj,off,k⟩
  refine ⟨n,ny.symm,hit,?_⟩
  rintro rfl
  exact LongHoleExchange.pin pc hh un np h st tu az hit

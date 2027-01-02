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
# long_hole_unblocked_opening_gains_gate

Topic: graphs   Node: 31127a50b4bb

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let P be an induced path of c sites with a full loser r in a region S off its closed neighborhood. The core consists of vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Take S minimum and a pair a,b closed by r, with a the first gate. Let x be a neighbor of r inside a branch T of S off the closed neighborhood of a,P. Suppose x loses there against that path with one vacancy but the original full line P wins throughout T. Then x sees a private entrance at one end of P missed by r.
-/

namespace LongHoleTight
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleFront
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S R : Set V} {x y u v a b r g : V}
set_option maxHeartbeats 1800000

omit [Fintype V] [DecidableRel G.Adj] in
theorem backGate (_pc : 3≤c) (ha : gate G (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) (c-1) a) :
    gate G p (c-1) a := by
  have eq (i) (hi : i ≤ c-1) :
      LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1) i = p i := by
    unfold LongHoleRoom.back
    rw [Nat.sub_sub_self hi]
  refine ⟨by rw [← eq 0 (by omega)]; exact ha.1,?_⟩
  intro i lo hi
  rw [← eq i hi]
  exact ha.2 i lo hi

omit [Fintype V] [DecidableRel G.Adj] in
theorem coreBack (pc : 3≤c) (rm : Room G p S (c-1)) (hr : r∈S)
    (hu : LongHoleUp.core G c p S r u) :
    LongHoleUp.core G c (LongHoleRoom.back p (c-1)) S r u := by
  refine ⟨hu.1,?_⟩
  intro K b a f
  have rev := LongHoleLock.flipRim pc (reverseRoom rm) hr f
  have eq (i) (hi : i ≤ c) : front a
      (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) i = front a p i := by
    rcases i with _|i
    · rfl
    change p (c-1-(c-1-i)) = p i
    rw [Nat.sub_sub_self (show i≤c-1 by omega)]
  have ga := backGate pc (a:=a) (p:=p) (by
    refine ⟨rev.path.edge 0 (by omega),?_⟩
    intro i lo hi
    exact rev.path.far 0 (i+1) (by omega) (by omega))
  have h : Rim G c (sites (front a p) r b c) (front a p) r b := by
    refine ⟨pushPath pc rm.path ga,⟨f.link,?_⟩,?_,?_,f.first.1,fun _ => Iff.rfl⟩
    · rintro (_|i) lo hi
      · omega
      exact rm.outside hr i (by omega)
    · rw [← eq c le_rfl]
      exact rev.last
    intro i hi
    rw [← eq i hi.le]
    exact rev.miss i hi
  exact (hu.2 h).symm

theorem fence (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (bs : base G c S)
    (rm : Room G p S (c-1)) (hr : r∈R) (k : bad G p r c c)
    (rs : R ⊆ S) (cr : (G.induce R).Connected)
    (hv : v∈R) (hy : y∈S) (yv : G.Adj y v)
    (gg : gate G p (c-1) g) (gy : G.Adj g y) (off : ∀ z∈R, ¬G.Adj g z)
    (hu : u∈R)
    (hits : ∀ z, gate G (LongHoleRoom.back p (c-1)) (c-1) z → G.Adj z v → G.Adj z u) :
    G.Adj y u := by
  have safeR (z) (hz : z∈R) := extendSafe (a:=g) pc (rm.outside (rs hz)) (fun e =>
    off z hz (flip e |>.resolve_left (fun eq => rm.outside (rs hz) 0 (by omega)
      (.inr (eq ▸ gg.1)))))
  have l : bad G (front g p) r c 0 := by
    have eq : LongHoleRoom.roster c 0 (front g p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨T,rt,t⟩ := getBranch pc rm gg hy gy (rs hr) (safeR r hr) (Nat.zero_le c) l
  have tr : R ⊆ T := LongHoleSquare.sealSubset t.room.closed
    (show R ⊆ safe G (front g p) c from fun _ hz => safeR _ hz) cr hr rt
  obtain ⟨b,w,bq,hw,bw⟩ := LongHoleFork.opposite pc bs t
  have out : y∉T := fun e => t.room.outside e 0 (by omega) (.inr gy.symm)
  have by' := (LongHoleFork.wall pc hh t bq hw bw (tr hv) hy yv out).2
  have gh : gate G (front g p) c y := by
    refine ⟨gy.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hy i (by omega)
  have h : Rim G c (sites (front g p) y b c) (front g p) y b :=
    ⟨t.room.path,gh,bq.1,bq.2,by'.symm,fun _ => Iff.rfl⟩
  have vb := LongHolePlain.fill pc np h (safeR v hv) yv
  have bu := hits b (bq.gateBack pc) vb.symm
  exact (LongHolePlain.fill pc np h.reverse (fun i _ => safeR u hu (c-i) (by omega)) bu).symm

end LongHoleTight

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleTight
set_option maxHeartbeats 2400000

theorem long_hole_unblocked_opening_gains_gate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c j : ℕ} {p : ℕ → V} {S H T : Set V} {x r a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r) (l : LongHoleRoom.bad G (LongHolePair.front a p) x c j)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c) :
    ∃ g, G.Adj g x ∧ ¬G.Adj g r ∧
      (LongHoleRoom.gate G p (c-1) g ∨ LongHoleRoom.gate G (LongHoleRoom.back p (c-1)) (c-1) g) := by
  by_contra no
  let q := LongHoleRoom.back p (c-1)
  let endAt (g : V) := gate G p (c-1) g ∨ gate G q (c-1) g
  let U := {s | s∈S ∧ ∀ g, endAt g → G.Adj g s → G.Adj g r}
  have ru : r∈U := ⟨hr,fun _ _ e => e⟩
  have xu : x∈U := ⟨t.sub xt,fun g gg gx => Classical.byContradiction fun miss =>
    no ⟨g,gx,miss,gg⟩⟩
  obtain ⟨R,rr,sub,cl,cr⟩ := HolePacking.region ru G
  have rs : R ⊆ S := fun _ hz => (sub hz).1
  have xR := cl _ rr _ xu xr.symm
  have bar : ∀ ⦃v w u⦄, v∈R → w∈S → w∉R → G.Adj v w →
      u∈R → LongHoleUp.core G c p S r u → G.Adj w u := by
    intro v w u hv hw out vw hu cu
    have rm := t.parent
    have hit (g) (gg : endAt g) (gv : G.Adj g v) : G.Adj g u := by
      have gr := (sub hv).2 g gg gv
      rcases gg with gg|gg
      · obtain ⟨z,f⟩ := LongHoleFront.cycle pc hh un bs rm hr k gg gr
        exact (cu.2 f).1.symm
      obtain ⟨z,f⟩ := LongHoleFront.cycle pc hh un bs (reverseRoom rm) hr (LongHoleSquare.turn k) gg gr
      exact ((coreBack pc rm hr cu).2 f).1.symm
    have ex : ∃ g, endAt g ∧ G.Adj g w ∧ ¬G.Adj g r := by
      by_contra none
      exact out (cl _ hv _ ⟨hw,fun g gg gw => Classical.byContradiction fun miss =>
        none ⟨g,gg,gw,miss⟩⟩ vw)
    obtain ⟨g,gg,gw,miss⟩ := ex
    have off (z) (hz : z∈R) (gz : G.Adj g z) := miss ((sub hz).2 g gg gz)
    rcases gg with gg|gg
    · exact fence pc hh np bs rm rr k rs cr hv hw vw.symm gg gw off hu (fun z gz => hit z (.inr gz))
    exact fence pc hh np bs (reverseRoom rm) rr (LongHoleSquare.turn k) rs cr hv hw vw.symm
      gg gw off hu (fun z gz => hit z (.inl (backGate pc gz)))
  obtain ⟨g,z,hz,gz,miss,gg⟩ :=
    long_hole_unblocked_opening_forces_exit pc hh un np bs rr k h t xt xr l guardT rs xR bar
  exact miss ((sub hz).2 g (.inl gg) gz)

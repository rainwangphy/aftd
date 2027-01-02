import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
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

/-!
# long_hole_unblocked_minimum_branch_on_hole

Topic: graphs   Node: b63db1bfc094

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let S be a minimum full losing region and T a branch of minimum cardinality in S among all extensions by one private entrance, over all paths. Some x in T of degree at least c+2 and some r in S each lie on a hole of length c+3 which the other caps at an edge incident to it. A cap has precisely the two endpoints of the edge as neighbors on the hole and lies outside it.
-/

namespace LongHoleOverlap
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S H : Set V} {x y a b r u g : V}
set_option maxHeartbeats 1800000

omit [Fintype V] [DecidableRel G.Adj] in
theorem frames (pc : 3≤c) (h : Rim G c H p r b)
    (sx : x∈safe G p c) (xr : G.Adj x r) (xb : G.Adj x b) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, r=f ⟨1,by omega⟩ ∧
      ∀ i, x ≠ f i ∧ (G.Adj x (f i) ↔ i.val=0 ∨ i.val=1) := by
  have path : Path G (front r p) (c+1) := by
    rcases h.path.push h.first.1 (by omega : 0<c) h.first.2 with u|⟨i,lt,le,_⟩
    · exact u
    omega
  have last : G.Adj b (front r p (c+1)) := h.last
  have miss (i) (lo : 1 ≤ i) (hi : i<c+1) : ¬near G b (front r p i) := by
    rcases i with _|i
    · omega
    exact h.miss i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front r p 0) from h.link.symm)
    (by omega) le_rfl last miss
  refine ⟨f,(hf ⟨1,by omega⟩).symm,?_⟩
  intro i
  rw [hf]
  obtain ⟨_|(_|i),lim⟩ := i
  · exact ⟨xb.ne,iff_of_true xb (.inl rfl)⟩
  · exact ⟨xr.ne,iff_of_true xr (.inr rfl)⟩
  have m := sx i (by omega)
  exact ⟨fun eq => m (.inl eq),iff_of_false (fun e => m (.inr e)) (by dsimp; omega)⟩

theorem invert (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (bs : base G c S) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (hx : x∈S) (xr : G.Adj x r)
    (gx : G.Adj g x) (gr : ¬G.Adj g r) (gg : gate G p (c-1) g) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x=f ⟨1,by omega⟩ ∧
      ∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1) := by
  have sr := extendSafe (a:=g) pc (rm.outside hr) (fun e => gr
    ((flip e).resolve_left (fun eq => rm.outside hr 0 (by omega) (.inr (eq ▸ gg.1)))))
  have l : bad G (front g p) r c 0 := by
    have eq : LongHoleRoom.roster c 0 (front g p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨T,rt,t⟩ := getBranch pc rm gg hx gx hr sr (Nat.zero_le c) l
  obtain ⟨b,w,bq,hw,bw⟩ := LongHoleFork.opposite pc bs t
  have out : x∉T := fun e => t.room.outside e 0 (by omega) (.inr gx.symm)
  have bx := (LongHoleFork.wall pc hh t bq hw bw rt hx xr out).2
  have gh : gate G (front g p) c x := by
    refine ⟨gx.symm,?_⟩
    rintro (_|i) hi hc
    · omega
    exact rm.outside hx i (by omega)
  have rim : Rim G c (sites (front g p) x b c) (front g p) x b :=
    ⟨t.room.path,gh,bq.1,bq.2,bx.symm,fun _ => Iff.rfl⟩
  exact frames pc rim sr xr.symm (LongHolePlain.fill pc np rim sr xr)

end LongHoleOverlap

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_minimum_branch_on_hole {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {S T : Set V} {a : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S)
    (t : LongHoleFork.Branch G c S T p a) (sm : LongHoleFork.leastBranch G c S T) :
    ∃ x∈T, ∃ r∈S, c+2 ≤ G.degree x ∧
      (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, r=f ⟨1,by omega⟩ ∧
        ∀ i, x ≠ f i ∧ (G.Adj x (f i) ↔ i.val=0 ∨ i.val=1)) ∧
      (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, x=f ⟨1,by omega⟩ ∧
        ∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1)) := by
  classical
  obtain ⟨b,w,bq,hw,bw⟩ := LongHoleFork.opposite pc bs t
  have guardT (z) (hz : z∈T) := LongHoleFork.noFull pc un hh t sm bq hw bw hz
  let L (j : ℕ) := j≤c ∧ ∃ x∈T, bad G (front a p) x c j
  have someGap : ∃ j, L j := by
    obtain ⟨y,hy,j,jc,k⟩ := t.loss
    exact ⟨j,jc,y,hy,k⟩
  let j := Nat.find someGap
  obtain ⟨jc,x,xt,l⟩ := (show L j from Nat.find_spec someGap)
  have pj : 0<j := by
    by_contra no
    have eq : LongHoleRoom.roster c j (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    apply guardT x xt
    rwa [bad,← eq]
  obtain ⟨r,hr,_,rx,ar,br,k⟩ := LongHoleFork.center pc un hh t sm bq hw bw xt l
  have gr : gate G (front a p) c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) hi hc
    · omega
    exact t.parent.outside hr i (by omega)
  have h : Rim G c (sites (front a p) r b c) (front a p) r b :=
    ⟨t.room.path,gr,bq.1,bq.2,br.symm,fun _ => Iff.rfl⟩
  have xb := LongHolePlain.fill pc np h (t.room.outside xt) rx
  have hd := long_hole_unblocked_first_gap_degree pc hh un np t.room t.conn h xt rx xb.symm l pj jc
    (fun i hi y hy ly => Nat.find_min someGap hi ⟨by omega,y,hy,ly⟩)
  obtain ⟨g,gx,miss,gg⟩ := long_hole_unblocked_opening_gains_gate pc hh un np bs hr k h t xt rx.symm l guardT
  refine ⟨x,xt,r,hr,hd,LongHoleOverlap.frames pc h (t.room.outside xt) rx.symm xb,?_⟩
  rcases gg with gg|gg
  · exact LongHoleOverlap.invert pc hh np bs t.parent hr k (t.sub xt) rx.symm gx miss gg
  exact LongHoleOverlap.invert pc hh np bs (reverseRoom t.parent) hr (LongHoleSquare.turn k)
    (t.sub xt) rx.symm gx miss gg

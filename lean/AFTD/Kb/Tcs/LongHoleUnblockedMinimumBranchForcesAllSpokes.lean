import AFTD.Prelude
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
# long_hole_unblocked_minimum_branch_forces_all_spokes

Topic: graphs   Node: 24d2593504fe

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. In any smallest branch in a minimum full losing region there is a vertex x of degree at least c+2. For some induced path f(0),...,f(c+1) with f(0) of degree at least c+2, every j from 1 to c+1 has an outside witness seeing exactly f(0),f(j) on the path. The last witness is x.
-/

namespace LongHoleComplete
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {q : ℕ → V} {x g : V}
set_option maxHeartbeats 1800000

def rich (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (x : V) : Prop :=
  ∃ f : SimpleGraph.pathGraph (c+2) ↪g G, c+2 ≤ G.degree (f ⟨0,by omega⟩) ∧
    ∀ j : Fin (c+2), 1 ≤ j.val → ∃ y, (j.val=c+1 → y=x) ∧ (∀ i, y≠f i) ∧
      ∀ i : Fin (c+2), G.Adj y (f i) ↔ i.val=0 ∨ i=j

theorem embed (pc : 3≤c) (path : Path G q c) (gg : gate G q c g)
    (xg : G.Adj x g) (xe : G.Adj x (q c)) (ox : ∀ i, i<c → ¬near G x (q i))
    (sp : ∀ i, i<c → ∃ y, G.Adj y g ∧ G.Adj y (q i) ∧
      (∀ j, j≤c → j≠i → ¬near G y (q j)) ∧ bad G q y c i) :
    rich G c x := by
  classical
  have all (i : Fin (c+1)) : ∃ y, (i.val=c → y=x) ∧ G.Adj y g ∧ G.Adj y (q i.val) ∧
      ∀ j, j≤c → j≠i.val → ¬near G y (q j) := by
    by_cases e : i.val=c
    · exact ⟨x,fun _ => rfl,xg,by rwa [e],fun j _ _ => ox j (by omega)⟩
    obtain ⟨y,yg,yi,m,_⟩ := sp i.val (by omega)
    exact ⟨y,fun h => (e h).elim,yg,yi,m⟩
  choose w eq hit ends omit' using all
  have inj : Function.Injective w := by
    intro i j e
    apply Fin.ext
    by_contra no
    exact omit' j i.val (by omega) no (.inr (e ▸ ends i))
  have free (i : Fin (c+1)) (j) (hj : j≤c) : w i ≠ q j := by
    by_cases ji : j=i.val
    · rw [ji]
      exact (ends i).ne
    exact fun e => omit' i j hj ji (.inl e)
  have deg : c+2 ≤ G.degree g := by
    let B := Finset.univ.image w
    have out : q 0 ∉ B := by
      intro mem
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
      exact free i 0 (by omega) e
    have sub : B ⊆ G.neighborFinset g := by
      intro v mem
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
      exact (G.mem_neighborFinset _ _).mpr (hit i).symm
    have le := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr gg.1) sub)
    rw [G.card_neighborFinset_eq_degree,Finset.card_insert_of_notMem out] at le
    simpa only [B,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using le
  have long : Path G (front g q) (c+1) := by
    rcases path.push gg.1 (by omega : 0<c) gg.2 with l|⟨i,lt,le,_⟩
    · exact l
    omega
  obtain ⟨f,hf⟩ := LongHoleSquare.pathEmbed (c:=c+2) (by omega) long
  refine ⟨f,by rw [hf];exact deg,?_⟩
  intro j hj
  let k : Fin (c+1) := ⟨j.val-1,by omega⟩
  refine ⟨w k,fun je => eq k (by dsimp only [k];omega),?_,?_⟩
  · intro i
    rw [hf]
    obtain ⟨_|i,lim⟩ := i
    · exact (hit k).ne
    exact free k i (by omega)
  intro i
  rw [hf]
  obtain ⟨_|i,lim⟩ := i
  · exact iff_of_true (hit k) (.inl rfl)
  change G.Adj (w k) (q i) ↔ _
  rw [Fin.ext_iff]
  constructor
  · intro edge
    have ik : i=k.val := by
      by_contra ne
      exact omit' k i (by omega) ne (.inr edge)
    right
    dsimp only [k] at *
    omega
  intro w'
  have e : i=k.val := by dsimp only [k] at *;omega
  rw [e]
  exact ends k

end LongHoleComplete

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_minimum_branch_forces_all_spokes {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {S T : Set V} {a : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S)
    (t : LongHoleFork.Branch G c S T p a) (sm : LongHoleFork.leastBranch G c S T) :
    ∃ x∈T, c+2 ≤ G.degree x ∧ LongHoleComplete.rich G c x := by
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
  obtain ⟨u,g,cu,_,gg,gx,gr,lg⟩ := long_hole_unblocked_opening_forces_front_gain
    pc hh un np bs hr k h t xt rx.symm l guardT
  obtain ⟨e,f,re⟩ := LongHoleArc.arc pc hh np bs t.parent hr k hr (.inl rfl) (t.sub xt)
    rx.symm gx gr gr gg
  have fe := LongHoleLock.flipRim pc t.parent (t.sub xt) f
  obtain ⟨v,vh⟩ := LongHoleFront.cycle pc hh un bs (reverseRoom t.parent) hr
    (LongHoleSquare.turn k) (LongHoleShared.entrance pc fe) re.symm
  have ue := ((LongHoleTight.coreBack pc t.parent hr cu).2 vh).1
  obtain ⟨q,path,eq,last,gq,sp⟩ :=
    long_hole_unblocked_new_gate_spokes pc hh un np bs hr k h t xt rx.symm guardT gr f ue lg
  refine ⟨x,xt,hd,LongHoleComplete.embed pc path gq gx.symm (by rw [last];exact f.link) ?_ sp⟩
  intro i hi
  rw [eq i hi]
  exact t.parent.outside (t.sub xt) i (by omega)

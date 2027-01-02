import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShiftHasOneNewLosingRegion
import AFTD.Kb.Tcs.LongHoleUnblockedEntranceIsPrivateToRegion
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
# long_hole_unblocked_external_spoke_merges_losing_regions

Topic: graphs   Node: 3ac48bac4f42

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite simple graph without induced cycles longer than c+3, without a pendant on an induced (c+3)-cycle, and without a stopped full line. Let S be a connected minimum full losing region off an induced path P on c sites with a full loss at r in S. Write q=P,e for an induced extension, with d,P,e,r in this order on an induced (c+3)-cycle. The shifted path consists of sites 2 through c of P followed by e. Suppose a vertex y seeing just site one on q misses all of S and loses against cops on the shifted path. The number of connected components outside the closed neighborhood of the shifted path with a full loss is strictly smaller than the corresponding number for P.
-/

namespace LongHoleDrop
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleMerge
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S W U : Set V} {y : V}
set_option maxHeartbeats 1700000

def losing (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Set (Set V) :=
  {W | Room G p W (c-1) ∧ (G.induce W).Connected ∧ ∃ z∈W, bad G p z c c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem rosterShift : LongHoleRoom.roster c c (fun i => q (i+1)) =
    LongHoleRoom.roster c 0 q := by
  funext i
  simp only [LongHoleRoom.roster,pos,if_pos i.isLt,if_neg (show ¬i.val<0 by omega)]

omit [DecidableRel G.Adj] in
theorem fewer {A B : Set (Set V)}
    (s : S∈A) (w : W∈A) (sw : S≠W)
    (stay : ∀ R∈B, R≠U → R∈A ∧ R≠S ∧ R≠W) : B.ncard<A.ncard := by
  classical
  let D := B \ {U}
  have a : insert W (insert S D) ⊆ A := by
    rintro R (rfl|rfl|r)
    · exact w
    · exact s
    exact (stay R r.1 r.2).1
  have sd : S∉D := fun z => (stay S z.1 z.2).2.1 rfl
  have wd : W∉insert S D := by
    rintro (eq|z)
    · exact sw eq.symm
    exact (stay W z.1 z.2).2.2 rfl
  have l := Set.ncard_le_ncard a
  rw [Set.ncard_insert_of_notMem wd,Set.ncard_insert_of_notMem sd] at l
  have sub : B ⊆ insert U D := by
    intro R h
    by_cases e : R=U
    · exact .inl e
    exact .inr ⟨h,e⟩
  exact lt_of_le_of_lt ((Set.ncard_le_ncard sub).trans (Set.ncard_insert_le U D)) l

end LongHoleDrop

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleMerge
  LongHoleDrop
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_external_spoke_merges_losing_regions {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p q : ℕ → V}
    {S H : Set V} {r d e y : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (path : LongHolePair.Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front d p) r e)
    (gy : LongHoleRoom.gate G q c y) (ly : LongHoleRoom.bad G q y c 0)
    (out : ∀ z∈S, ¬G.Adj y z) :
    (LongHoleDrop.losing G c (fun i => q (i+1))).ncard < (LongHoleDrop.losing G c p).ncard := by
  classical
  obtain ⟨U,ur,cu,all,pres⟩ :=
    long_hole_unblocked_shift_has_one_new_losing_region pc hh un np bs cs rm hr k path eq last h
  have yu := all y gy
  obtain ⟨v,vy,lv,off⟩ := align path.walk (le_refl c) ly
  have sv : v∈safe G p (c-1) := fun i hi => by
    rw [← eq i (by omega)]
    exact off i (by omega) (by omega)
  have yv := (vy.resolve_left (fun a => off 0 (by omega) (by omega) (.inr (a.symm ▸ gy.1)))).symm
  have vs : v∉S := fun m => out v m yv
  have ro : LongHoleRoom.roster c c q = LongHoleRoom.roster c c p := by
    funext i
    simp only [LongHoleRoom.roster,pos,if_pos i.isLt,eq i.val i.isLt]
  obtain ⟨W,vw,sub,cl,cw⟩ := HolePacking.region sv G
  have wo : W∈losing G c p :=
    ⟨⟨rm.path,sub,cl⟩,cw,v,vw,by rwa [bad,← ro]⟩
  have vu := ur.closed _ yu _ (shiftSafe pc hh un np bs cs rm hr k eq last h sv vs) yv
  apply fewer (U:=U) (show S∈losing G c p from ⟨rm,cs,r,hr,k⟩) wo (fun a => vs (a.symm ▸ vw))
  rintro R ⟨rr,cr,z,zr,lz⟩ ne
  have l : bad G q z c 0 := by rwa [bad,rosterShift] at lz
  obtain ⟨dis,pr,loss⟩ := pres R rr cr ne ⟨z,zr,l⟩
  refine ⟨⟨pr,cr,loss⟩,?_,?_⟩
  · intro a
    exact Set.disjoint_left.mp dis (a.symm ▸ hr) hr
  intro a
  exact Set.disjoint_left.mp (apart rr ur cr cu ne) (a.symm ▸ vw) vu

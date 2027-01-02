import AFTD.Prelude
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
# long_hole_unblocked_shift_has_one_new_losing_region

Topic: graphs   Node: dec99cc68125

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite simple graph without induced cycles longer than c+3, without a pendant on an induced (c+3)-cycle, and without a stopped full line. Let S be a connected minimum full losing region off an induced path P on c sites with a full loss at r in S. Write q=P,e for an induced extension, with d,P,e,r in this order on an induced (c+3)-cycle. The shifted path consists of sites 2 through c of P followed by e. Some connected region U off the shifted path contains every vertex seeing only the first site of q on q. Every other connected region with a full loss for the shifted path is disjoint from S and is also a region with a full loss for P.
-/

namespace LongHoleMerge
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S T H K U W : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 1900000

omit [Fintype V] [DecidableRel G.Adj] in
theorem cut (pc : 3≤c) (path : Path G q c) :
    Path G (fun i => q (i+1)) (c-1) :=
  ⟨fun i => path.walk (i+1), fun i hi => path.edge (i+1) (by omega),
   fun i j lt hi => path.far (i+1) (j+1) (by omega) (by omega)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem atEnd (pc : 3≤c) (path : Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (h : Rim G c H (front d p) r e) (sr : r∈safe G p (c-1)) :
    Rim G c (sites q d r c) q d r := by
  have g := entrance pc h
  refine ⟨path,⟨by rw [eq 0 (by omega)];exact g.1,?_⟩,by rw [last];exact h.link,?_,
    h.first.1.symm,fun _ => Iff.rfl⟩
  · intro i lo hi
    rcases hi.lt_or_eq with l|w
    · rw [eq _ l]
      exact g.2 i lo (by omega)
    rw [w,last]
    exact fun v => h.miss 0 (by omega) (flip v)
  intro i hi
  rw [eq i hi]
  exact sr i (by omega)

theorem boundary (pc : 3≤c) (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (path : Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (h : Rim G c H (front d p) r e) :
    ∃ u∈S, G.Adj d u ∧ u∈safe G q c ∧ ∀ z, gate G q c z → G.Adj d z ∨ G.Adj u z := by
  have w := atEnd pc path eq last h (rm.outside hr)
  have f := LongHoleLock.flipRim pc rm hr h
  have rp := reverseRoom rm
  obtain ⟨u,j,ur,su,_,_⟩ := fromFull pc un rp.path (entrance pc f)
    (rp.outside hr) (LongHoleSquare.turn k)
  have ru := (ur.resolve_left (fun v => su 0 (by omega) (.inr (v.symm ▸ h.link)))).symm
  have us := rp.closed _ hr _ (dropSafe pc su) ru
  have uq : u∈safe G q c := by
    intro i hi
    rcases hi.lt_or_eq with l|a
    · rw [eq _ l]
      exact rm.outside us i (by omega)
    rw [a,last]
    exact su 0 (by omega)
  refine ⟨u,us,(LongHolePlain.fill pc np f su ru).symm,uq,?_⟩
  intro z gz
  by_cases zr : G.Adj z r
  · right
    have h' : Rim G c (sites q z r c) q z r :=
      ⟨path,gz,w.last,w.miss,zr,fun _ => Iff.rfl⟩
    exact LongHolePlain.fill pc np h'.reverse (fun i _ => uq (c-i) (by omega)) ru
  exact .inl (LongHolePlain.headLink pc np w gz zr)

theorem unique (pc : 3≤c) (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (path : Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (h : Rim G c H (front d p) r e) :
    ∃ U, Room G (fun i => q (i+1)) U (c-1) ∧ (G.induce U).Connected ∧
      ∀ z, gate G q c z → z∈U := by
  obtain ⟨u,_,du,uq,bar⟩ := boundary pc un np rm hr k path eq last h
  have safeG (z) (gz : gate G q c z) : z∈safe G (fun i => q (i+1)) (c-1) :=
    fun i hi => gz.2 (i+1) (by omega) (by omega)
  obtain ⟨U,dt,s,cl,conn⟩ := HolePacking.region (safeG d
    (atEnd pc path eq last h (rm.outside hr)).first) G
  have ut := cl _ dt u (fun i hi => uq (i+1) (by omega)) du
  refine ⟨U,⟨cut pc path,s,cl⟩,conn,?_⟩
  intro z gz
  exact (bar z gz).elim (cl _ dt z (safeG _ gz)) (cl _ ut z (safeG _ gz))

theorem apart (rm : Room G p S c) (w : Room G p W c) (cs : (G.induce S).Connected)
    (cw : (G.induce W).Connected) (ne : S ≠ W) : Disjoint S W := by
  rw [Set.disjoint_left]
  intro x hx hw
  exact ne (Set.Subset.antisymm (LongHoleSquare.sealSubset w.closed rm.outside cs hx hw)
    (LongHoleSquare.sealSubset rm.closed w.outside cw hw hx))

theorem shiftSafe (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (cs : (G.induce S).Connected)
    (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (eq : ∀ i, i<c → q i=p i) (last : q c=e) (h : Rim G c H (front d p) r e)
    (sy : y∈safe G p (c-1)) (out : y∉S) :
    y∈safe G (fun i => q (i+1)) (c-1) := by
  have rp := reverseRoom rm
  have ge := entrance pc (LongHoleLock.flipRim pc rm hr h)
  obtain ⟨_,_,_,_,_,_,_,see⟩ := long_hole_unblocked_entrance_is_private_to_region pc hh un np
    bs cs rp hr (LongHoleSquare.turn k) ge hr h.link.symm
  intro i hi
  rcases lt_or_eq_of_le (show i+1 ≤ c by omega) with l|a
  · change ¬near G y (q (i+1))
    rw [eq _ l]
    exact sy _ (by omega)
  change ¬near G y (q (i+1))
  rw [a,last]
  intro hit
  have ye := hit.resolve_left (fun b => sy (c-1) (by omega) (.inr (b.symm ▸ (show G.Adj e (p (c-1))
    from by simpa only [LongHoleRoom.back,Nat.sub_zero] using ge.1))))
  exact out (see y (fun j hj => sy (c-1-j) (by omega)) ye.symm).1

end LongHoleMerge

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleMerge
set_option maxHeartbeats 2400000

theorem long_hole_unblocked_shift_has_one_new_losing_region {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p q : ℕ → V}
    {S H : Set V} {r d e : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (path : LongHolePair.Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front d p) r e) :
    ∃ U, LongHoleRoom.Room G (fun i => q (i+1)) U (c-1) ∧ (G.induce U).Connected ∧
      (∀ z, LongHoleRoom.gate G q c z → z∈U) ∧
      ∀ W, LongHoleRoom.Room G (fun i => q (i+1)) W (c-1) → (G.induce W).Connected →
        W ≠ U → (∃ w∈W, LongHoleRoom.bad G q w c 0) →
        Disjoint W S ∧ LongHoleRoom.Room G p W (c-1) ∧ ∃ w∈W, LongHoleRoom.bad G p w c c := by
  obtain ⟨U,ur,cu,gg⟩ := LongHoleMerge.unique pc un np rm hr k path eq last h
  refine ⟨U,ur,cu,gg,?_⟩
  rintro W wr cw ne ⟨w,hw,l⟩
  have dis := apart wr ur cw cu ne
  have off : W ⊆ safe G p (c-1) := by
    intro z hz i hi
    rw [← eq i (by omega)]
    rcases i with _|i
    · intro hit
      have z0 := hit.resolve_left (fun a => wr.outside hz 0 (by omega) (.inr
        (show G.Adj z (q 1) from a.symm ▸ path.edge 0 (by omega))))
      have gz : gate G q c z := by
        refine ⟨z0,?_⟩
        intro j lo hj
        have v := wr.outside hz (j-1) (by omega)
        simpa only [Nat.sub_add_cancel lo] using v
      exact Set.disjoint_left.mp dis hz (gg z gz)
    exact wr.outside hz i (by omega)
  have ws : Disjoint W S := by
    rw [Set.disjoint_left]
    intro z hz zs
    have sub := LongHoleSquare.sealSubset rm.closed off cw hz zs
    have quietW : quiet G c (c-1) (fun i => q (i+1)) w := by
      have ro : hold c (c-1) (fun i => q (i+1)) = LongHoleRoom.roster c 0 q := by
        funext i
        simp only [hold,LongHoleRoom.roster,pos,if_neg (show ¬i.val<0 by omega),
          min_eq_left (by omega : i.val ≤ c-1)]
      rwa [quiet,ro]
    have same := Set.eq_of_subset_of_ncard_le sub (bs W (c-1) sub
      ⟨by omega,_,_,wr,hw,quietW⟩).1
    have e' := wr.outside (show r∈W from same.symm ▸ hr) (c-1) le_rfl
    apply e'
    change near G r (q (c-1+1))
    rw [Nat.sub_add_cancel (show 1≤c by omega),last]
    exact .inr h.link
  have closed : HolePacking.sealed G (safe G p (c-1)) W := by
    intro z hz y sy zy
    have out : y∉S := fun ys => Set.disjoint_left.mp ws hz (rm.closed _ ys _ (off hz) zy.symm)
    exact wr.closed _ hz _ (shiftSafe pc hh un np bs cs rm hr k eq last h sy out) zy
  refine ⟨ws,⟨rm.path,off,closed⟩,?_⟩
  obtain ⟨v,vw,lv,m⟩ := align path.walk (le_refl c) l
  have sv : v∈safe G p (c-1) := fun i hi => by
    rw [← eq i (by omega)]
    exact m _ (by omega) (by omega)
  have hv := vw.elim (fun a => show v∈W from a.symm ▸ hw) (fun e => closed _ hw _ sv e.symm)
  refine ⟨v,hv,?_⟩
  have ro : LongHoleRoom.roster c c q = LongHoleRoom.roster c c p := by
    funext i
    simp only [LongHoleRoom.roster,pos,if_pos i.isLt,eq i.val i.isLt]
  rwa [bad,← ro]

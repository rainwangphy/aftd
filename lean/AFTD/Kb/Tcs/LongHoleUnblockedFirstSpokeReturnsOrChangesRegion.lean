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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_first_spoke_returns_or_changes_region

Topic: graphs   Node: 6e37fc6ad956

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite simple graph without induced cycles longer than c+3, without a pendant on an induced (c+3)-cycle, and without a stopped full line. Let S be a connected minimum full losing region off an induced path P on c sites with a full loss at r in S. Suppose a,P,b,r and g,P,e,x form induced (c+3)-cycles in those orders. Let x see r and lie in a branch T of S off a,P, with P winning throughout T and g missing r. Let q=P,e. Suppose y sees just site one on q and loses against cops on sites 2 through c and e. Then y misses all of T. Either y sees r, the same members of S close both pairs a,b and y,e through P, and T is a region off y,P, or y misses all of S and there is a full P-loss outside S and off the closed neighborhood of P.
-/

namespace LongHoleMatch
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S T H K : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 1600000


theorem recover (pc : 3≤c) (un : ¬stopped G c)
    (path : Path G q c) (eq : ∀ i, i<c → q i=p i)
    (gy : gate G q c y) (l : bad G q y c 0) :
    ∃ w z, G.Adj y w ∧ w∈safe G q c ∧ near G z w ∧ z∈safe G p (c-1) ∧ bad G p z c c := by
  let b := LongHoleRoom.back q c
  have wb : Path G b c :=
    (reverseRoom (show Room G q (safe G q c) c from
      ⟨path,Set.Subset.rfl,fun _ _ _ hs _ => hs⟩)).path
  have sy : y∈safe G b (c-1) := fun i hi => gy.2 (c-i) (by omega) (by omega)
  have lb := reverseBad l (Nat.zero_le c)
  rw [Nat.sub_zero] at lb
  obtain ⟨w,j,wy,sw,_,lw⟩ := LongHoleBeyond.gap pc (fun e => un e.1) wb sy lb
  have s : w∈safe G q c := by
    intro i hi
    have m := sw (c-i) (by omega)
    change ¬near G w (q (c-(c-i))) at m
    rwa [Nat.sub_sub_self hi] at m
  have yw := (wy.resolve_left (fun e => s 0 (by omega) (.inr (e.symm ▸ gy.1)))).symm
  obtain ⟨z,zw,lz,off⟩ := align wb.walk (Nat.zero_le c) lw
  have sz : z∈safe G p (c-1) := by
    intro i hi
    have m := off (c-i) (by omega) (by omega)
    change ¬near G z (q (c-(c-i))) at m
    rwa [Nat.sub_sub_self (show i≤c by omega),eq i (by omega)] at m
  have k := reverseBad lz (Nat.zero_le c)
  rw [Nat.sub_zero] at k
  have rq : LongHoleRoom.roster c c (LongHoleRoom.back b c) = LongHoleRoom.roster c c p := by
    funext i
    simp only [b,LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
    rw [Nat.sub_sub_self i.isLt.le,eq i.val i.isLt]
  refine ⟨w,z,yw,s,zw,sz,?_⟩
  rwa [bad,rq] at k

theorem central (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (cs : (G.induce S).Connected)
    (rm : Room G p S (c-1)) (hd : Room G (front d p) T c)
    (hr : r∈S) (hx : x∈S) (xt : x∈T)
    (f : Rim G c K (front g p) x e) (v : Rim G c H (front d p) r e)
    (qpath : Path G q c) (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (gy : gate G q c y) (wy : ∀ m∈T, ¬G.Adj m y)
    (hu : u∈S) (uq : u∈safe G q c) (yu : G.Adj y u) (gu : ¬G.Adj g u) :
    G.Adj y r := by
  have off : S ⊆ safe G q (c-1) := by
    intro z hz i hi
    rw [eq i (by omega)]
    exact rm.outside hz i hi
  have neq (z) (hz : z∈S) : z ≠ q c := by
    intro ze
    exact off hz (c-1) le_rfl (.inr (ze.symm ▸ (show G.Adj (q c) (q (c-1)) from by
      have w := qpath.edge (c-1) (by omega)
      rw [Nat.sub_add_cancel (show 1≤c by omega)] at w
      exact w.symm)))
  obtain ⟨m,hm,ym,me⟩ := LongHoleShadow.common pc hh qpath cs off hu yu.symm gy hr
    (by rw [last];exact v.link) neq
  rw [last] at me
  have rp := reverseRoom rm
  have fe := LongHoleLock.flipRim pc rm hx f
  have dv := LongHoleLock.flipRim pc rm hr v
  have ge := entrance pc fe
  have su := safeAdd pc rp hu ge (fun w => uq c le_rfl (.inr (by rw [last];exact w)))
  have mu : G.Adj m u := by
    have endq : G.Adj m (q c) := by rw [last];exact me
    have z : Rim G c (sites q y m c) q y m :=
      ⟨qpath,gy,endq,fun i hi => off hm i (by omega),ym,fun _ => Iff.rfl⟩
    exact (LongHolePlain.fill pc np z uq yu).symm
  have mg : ¬G.Adj m g := by
    intro w
    have z := LongHoleUp.center fe (rp.outside hm) me w
    exact gu (LongHolePlain.fill pc np z su mu).symm
  have mx := LongHolePlain.fill pc np f.reverse
    (fun i _ => safeAdd pc rm hm (entrance pc f) mg (c-i) (by omega)) me.symm
  have md : G.Adj m d := by
    by_contra no
    exact wy m (hd.closed _ xt _ (safeAdd pc rm hm (entrance pc v) no) mx.symm) ym.symm
  have ud := LongHolePlain.fill pc np (LongHoleUp.center dv (rp.outside hm) me md) su mu
  have ur := LongHolePlain.fill pc np dv.reverse (fun i _ => su (c-i) (by omega)) ud.symm
  have ry := LongHoleCross.through pc hh qpath uq gy yu ur.symm
    (by rw [last];exact v.link) (fun i hi => off hr i (by omega))
  exact ry

end LongHoleMatch

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2100000

theorem long_hole_unblocked_first_spoke_returns_or_changes_region {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p q : ℕ → V}
    {S T H K : Set V} {r x a b g e y : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c)
    (gr : ¬G.Adj g r)
    (f : LongHoleCircuit.Rim G c K (LongHolePair.front g p) x e)
    (cs : (G.induce S).Connected) (path : LongHolePair.Path G q c)
    (eq : ∀ i, i<c → q i=p i) (last : q c=e)
    (gy : LongHoleRoom.gate G q c y) (ly : LongHoleRoom.bad G q y c 0) :
    (∀ m∈T, ¬G.Adj m y) ∧
    ((G.Adj y r ∧ LongHoleStock.centers G S a b = LongHoleStock.centers G S y e ∧
        LongHoleRoom.Room G (LongHolePair.front y p) T c) ∨
      ((∀ z∈S, ¬G.Adj y z) ∧ ∃ z∈LongHoleRoom.safe G p (c-1),
        z∉S ∧ LongHoleRoom.bad G p z c c)) := by
  have rm := t.parent
  obtain ⟨d,w,xd,_,_⟩ := LongHoleSide.opposite pc hh un np bs rm hr k (t.sub xt) xr gr f
  have room := (long_hole_unblocked_common_cap_centers pc hh un np hr k h w t xt xr xd).2
  have clear (v) (hv : v∈T) (vy : G.Adj v y) : False := by
    have wins (z) (hz : z∈T) :
        CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back (front d p) c)) z := by
      by_contra losing
      have eq : LongHoleRoom.roster c c (LongHoleRoom.back (front d p) c) =
          LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
        funext i
        simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
        rw [show c-i.val=c-1-i.val+1 by omega]; rfl
      rw [eq] at losing
      have orig : bad G p z c c := by
        have rev := LongHoleSquare.turn (show bad G (LongHoleRoom.back p (c-1)) z c c from losing)
        have e' : LongHoleRoom.roster c c (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) =
            LongHoleRoom.roster c c p := by
          funext i
          simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
          rw [Nat.sub_sub_self (show i.val≤c-1 by omega)]
        rwa [bad,e'] at rev
      exact guardT z hz orig
    have guards := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
      (reverseRoom room) t.conn (endGate w.last w.miss) xt f.link.symm wins).1 v hv y (.inr vy)
    have move := reverseBad ly (Nat.zero_le c)
    rw [Nat.sub_zero] at move
    have ro : LongHoleRoom.roster c c (LongHoleRoom.back q c) =
        LongHoleRoom.roster c c (front e (LongHoleRoom.back (front d p) c)) := by
      funext i
      simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
      obtain ⟨_|i,hi⟩ := i
      · exact last
      change q (c-(i+1)) = front d p (c-i)
      rw [eq _ (by omega),show c-i=c-(i+1)+1 by omega]
      rfl
    exact move (by rwa [ro])
  refine ⟨clear,?_⟩
  obtain ⟨u,z,yu,uq,zu,sz,lz⟩ := LongHoleMatch.recover pc un path eq gy ly
  have su : u∈safe G p (c-1) := fun i hi => by rw [← eq i (by omega)];exact uq i (by omega)
  have gp : gate G p (c-1) y := by
    refine ⟨by rw [← eq 0 (by omega)];exact gy.1,?_⟩
    intro i lo hi
    rw [← eq i (by omega)]
    exact gy.2 i lo (by omega)
  by_cases contact : ∃ m∈S, G.Adj y m
  · left
    obtain ⟨m,hm,ym⟩ := contact
    obtain ⟨_,_,_,_,_,_,_,all⟩ := long_hole_unblocked_entrance_is_private_to_region pc hh un np
      bs cs rm hr k gp hm ym
    have hu := (all u su yu).1
    have gu : ¬G.Adj g u := by
      intro gu
      have ue : ¬G.Adj u e := fun l => uq c le_rfl (.inr (by rw [last]; exact l))
      obtain ⟨ut,inside⟩ := (long_hole_unblocked_new_gate_excludes_full_losses pc hh un np
        bs hr k h t xt xr guardT gr f).2 u hu gu ue
      apply guardT z _ lz
      exact zu.elim (fun e => e.symm ▸ ut) (fun w => inside z (rm.closed _ hu _ sz w.symm) w.symm)
    have yr := LongHoleMatch.central pc hh np cs rm room hr (t.sub xt) xt f w path eq last gy
      clear hu uq yu gu
    have ze : ¬near G y e := by rw [← last];exact gy.2 c (by omega) le_rfl
    have zrim : Rim G c (sites (front y p) r e c) (front y p) r e := by
      refine ⟨pushPath pc rm.path gp,internal pc rm hr yr.symm,?_,?_,w.link,fun _ => Iff.rfl⟩
      · rw [show c=c-1+1 by omega]
        change G.Adj e (p (c-1+1-1))
        have l := w.last
        rw [show c=c-1+1 by omega] at l
        exact l
      rintro (_|i) hi
      · exact fun edge => ze (flip edge)
      exact w.miss (i+1) hi
    exact ⟨yr,long_hole_unblocked_common_cap_centers pc hh un np hr k h zrim t xt xr (clear x xt)⟩
  right
  refine ⟨fun v hv yv => contact ⟨v,hv,yv⟩,z,sz,?_,lz⟩
  intro zs
  exact contact ⟨u,zu.elim (fun e => e ▸ zs) (fun w => rm.closed _ zs _ su w),yu⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedGainForcesShortcutOnSameHole
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapForcesReverseShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthWithoutMinimality
import AFTD.Kb.Tcs.LongHoleUnblockedEntranceIsPrivateToRegion
import AFTD.Kb.Tcs.LongHoleUnblockedShiftHasOneNewLosingRegion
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
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_local_loss_persistence

Topic: graphs   Node: 951caa754375

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle and no stopped full line. With sites of an induced path P numbered 1 through c, mark a vertex if it defeats the c cops in a deployment on an induced path of c+1 sites containing sites 2 through c-1 of P. The deployment leaves one vacancy. If this vacancy is internal, the vertex must also be clear of the whole path. Take a set A outside the closed neighborhood of P. Suppose every marked vertex outside A touching A and clear of sites 2 through c sees every member of A. Fix u,y in A where y defeats the cops on u and sites 2 through c. Take x seeing all of A and clear of 2 through c. Then every neighbor v of u seeing site 2 and clear of x and 3 through c sees y.
-/

namespace LongHoleLive
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2700000
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {R A H : Set V} {x y u v z w a b n : V}
def span (p q : ℕ → V) (c : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i<c-1 → ∃ k≤c, q k=p i

def marked (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (x : V) : Prop :=
  ∃ q j, Path G q c ∧ span p q c ∧ j≤c ∧ bad G q x c j ∧ (j=0 ∨ j=c ∨ x∈safe G q c)

structure Closed (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (R : Set V) : Prop where
  clear : ∀ ⦃k⦄, k∈R → k∈safe G p (c-1)
  step : ∀ ⦃i j k⦄, i∈R → j∈R → near G k i → ¬G.Adj k j → tail G p c k → marked G p c k → k∈R

omit [Fintype V] [DecidableRel G.Adj] in
theorem folds (step : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (z x : V) :
    span p q c ∧ span p (front z (LongHoleRoom.back q c)) c ∧
    span p (front x (front z (LongHoleRoom.back q c))) c ∧ span p (front x q) c := by
  refine ⟨fun i lo hi => ⟨i+1,by omega,step i lo (by omega)⟩,?_,?_,
    fun i lo hi => ⟨i+1+1,by omega,step i lo (by omega)⟩⟩
  · intro i lo hi
    refine ⟨c-(i+1)+1,by omega,?_⟩
    change q (c-(c-(i+1)))=_
    rw [Nat.sub_sub_self (by omega : i+1≤c), step i lo (by omega)]
  intro i lo hi
  refine ⟨c-(i+1)+1+1,by omega,?_⟩
  change q (c-(c-(i+1)))=_
  rw [Nat.sub_sub_self (by omega : i+1≤c), step i lo (by omega)]

theorem roll {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p P : ℕ → V} {H : Set V} {x z w : V}
    (pc : 3≤c) (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (step : ∀ i, 1 ≤ i → i<c → p (i+1)=P i)
    (h : Rim G c H p x z) (wu : G.Adj w (p 0)) (wz : G.Adj w z)
    (sw : ∀ i, 1 ≤ i → i≤c → ¬near G w (p i)) (l : bad G p w c 0) :
    (∃ t, marked G P c t ∧ G.Adj t (p 0) ∧ G.Adj t (p 1) ∧ ¬near G t x ∧ ¬near G t z ∧
      ∀ i, 2 ≤ i → i≤c → ¬near G t (p i)) ∨
    (let d := front z (LongHoleRoom.back p c)
     ∃ r t j, G.Adj r w ∧ G.Adj r x ∧ G.Adj r (p 0) ∧ r ∈ safe G d c ∧
       bad G d r c c ∧ G.Adj t r ∧ t ∈ safe G (front x d) c ∧ j≤c ∧
       bad G (front x d) t c j ∧ ¬near G t (p 0) ∧ ¬near G t (p 1)) := by
  let d := front z (LongHoleRoom.back p c)
  have left : Rim G c H d x (p 0) := by
    have k := h.reverse.shift pc
    change Rim G c H d x (p (c-c)) at k
    rwa [Nat.sub_self] at k
  have hw : Rim G c (sites p w z c) p w z :=
    ⟨h.path,⟨wu,sw⟩,h.last,h.miss,wz,fun _ => Iff.rfl⟩
  have lw : Rim G c (sites p w z c) d w (p 0) := by
    have k := hw.reverse.shift pc
    change Rim G c (sites p w z c) d w (p (c-c)) at k
    rwa [Nat.sub_self] at k
  have last : d c=p 1 := by
    change front z (LongHoleRoom.back p c) c = _
    rw [show c=c-1+1 by omega]
    change p (c-1+1-(c-1)) = _
    rw [show c-1+1-(c-1)=1 by omega]
  have edge : Rim G c H (front x d) (p 0) (p 1) := by
    have k := left.shift pc
    rwa [last] at k
  have ld : bad G d w c 0 := by
    have q := reverseBad l (Nat.zero_le c)
    rw [Nat.sub_zero] at q
    have eq : LongHoleRoom.roster c 0 d =
        LongHoleRoom.roster c c (LongHoleRoom.back p c) := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨r,e,lr,miss⟩ := align left.path.walk (le_refl c) ld
  have sr : r ∈ safe G d (c-1) := fun i hi => miss i (by omega) (by omega)
  have rw' : G.Adj r w :=
    e.resolve_left (fun eq => sr 0 (by omega) (.inr (eq.symm ▸ wz)))
  have sh : Path G d (c-1) :=
    ⟨left.path.walk,fun i hi => left.path.edge i (by omega),
      fun i k ik hk => left.path.far i k ik (by omega)⟩
  have gx : gate G d (c-1) x := ⟨left.first.1,fun i lo hi => left.first.2 i lo (by omega)⟩
  obtain ⟨t,j,tr,st,jc,lt⟩ := fromFull pc un sh gx sr lr
  have mt : marked G P c t :=
    ⟨_,_,edge.path,(folds step z x).2.2.1,jc,lt,.inr (.inr st)⟩
  have mr : marked G P c r :=
    ⟨_,_,left.path,(folds step z x).2.1,le_rfl,lr,.inr (.inl rfl)⟩
  have done (t1 : G.Adj t (p 1)) :
      ∃ t, marked G P c t ∧ G.Adj t (p 0) ∧ G.Adj t (p 1) ∧ ¬near G t x ∧ ¬near G t z ∧
        ∀ i, 2 ≤ i → i≤c → ¬near G t (p i) := by
    have t0 := LongHolePlain.fill pc np edge.reverse
      (fun i hi => st (c-i) (by omega)) t1.symm
    refine ⟨t,mt,t0,t1,st 0 (by omega),st 1 (by omega),?_⟩
    intro i lo hi
    have k := st (c-i+2) (by omega)
    change ¬near G t (p (c-(c-i))) at k
    rwa [Nat.sub_sub_self hi] at k
  by_cases r1 : G.Adj r (p 1)
  · left
    rcases tr with eq|adj
    · exact done (eq.symm ▸ r1)
    by_cases rx : G.Adj r x
    · have k : Rim G c (sites d x r c) d x r :=
        ⟨left.path,left.first,by rwa [last],fun i hi => sr i (by omega),rx.symm,
          fun _ => Iff.rfl⟩
      have hit := LongHolePlain.fill pc np (k.shift pc) st adj.symm
      rw [last] at hit
      exact done hit
    have nx : ¬near G r x := fun e => rx (e.resolve_left
      (fun eq => sr 0 (by omega) (.inr (eq.symm ▸ h.link))))
    refine ⟨r,mr,LongHolePlain.fill pc np edge.reverse
      (fun i hi => extendSafe pc sr nx (c-i) (by omega)) r1.symm,r1,nx,
      sr 0 (by omega),?_⟩
    intro i lo hi
    have k := sr (c-i+1) (by omega)
    change ¬near G r (p (c-(c-i))) at k
    rwa [Nat.sub_sub_self hi] at k
  have s : r∈safe G d c := by
    intro i hi
    rcases lt_or_eq_of_le hi with lt|eq
    · exact sr i (by omega)
    subst i
    rw [last]
    exact fun e => r1 (e.resolve_left (fun eq => sr (c-1) le_rfl
      (.inr (show G.Adj r (d (c-1)) by
        rw [eq,← last]
        simpa only [Nat.sub_add_cancel (by omega : 1≤c)] using
          (left.path.edge (c-1) (by omega)).symm))))
  have r0 := LongHolePlain.fill pc np lw s rw'.symm
  have rx := LongHolePlain.fill pc np left.reverse (fun i hi => s (c-i) (by omega)) r0.symm
  have t1 : ¬near G t (p 1) ∨ G.Adj t (p 1) := by
    by_cases hit : near G t (p 1)
    · exact .inr (hit.resolve_left (fun eq => st c le_rfl
        (.inr (eq.symm ▸ edge.last))))
    exact .inl hit
  rcases t1 with no|adj
  · right
    refine ⟨r,t,j,rw',rx,r0,s,lr,tr.resolve_left
      (fun eq => st 0 (by omega) (.inr (eq.symm ▸ rx))),st,jc,lt,?_,no⟩
    intro hit
    have e := hit.resolve_left (fun eq => st 0 (by omega) (.inr (eq.symm ▸ h.first.1.symm)))
    exact no (.inr (LongHolePlain.fill pc np edge st e.symm))
  exact .inl (done adj)


theorem forward (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (stb : Closed G p c A) (hu : u∈A) (hy : y∈A)
    (allx : ∀ k∈A, G.Adj x k)
    {D : Set V} (f : Rim G c D q x z)
    (step : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (h0 : q 0=u)
    (sy : y∈safe G q c) (zy : G.Adj z y) (ly : bad G q y c 1) :
    ∃ w, G.Adj w (q 0) ∧ G.Adj w z ∧
      (∀ i, 1 ≤ i → i≤c → ¬near G w (q i)) ∧ bad G q w c 0 := by
  obtain ⟨w,e,lw,m⟩ := align f.path.walk (Nat.zero_le c) ly
  have sw (i) (lo : 1 ≤ i) (hi : i≤c) : ¬near G w (q i) := m i hi (by omega)
  have wu : G.Adj w u := by
    by_contra no
    have off (i) (lo : 1 ≤ i) (hi : i≤c-1) : ¬near G w (p i) := by
      rw [← step i lo (by omega)]
      exact sw _ (by omega) (by omega)
    have mw : marked G p c w := ⟨_,_,f.path,(folds step z x).1,Nat.zero_le c,lw,.inl rfl⟩
    have ws := stb.step hy hu e no off mw
    have xw := allx _ ws
    let d := LongHoleRoom.back q c
    have left : Rim G c D (front z d) x u := by
      have k := f.reverse.shift pc
      rw [show LongHoleRoom.back q c c=u by rw [LongHoleRoom.back,Nat.sub_self,h0]] at k
      exact k
    have sd : w∈safe G d (c-1) := fun i hi => sw (c-i) (by omega) (by omega)
    have wz : G.Adj w z := by
      by_contra miss
      have nz : ¬near G w z := fun t => miss (t.resolve_left
        (fun eq => sw c (by omega) le_rfl (.inr (eq.symm ▸ f.last))))
      exact no (fill pc np left (extendSafe pc sd nz) xw)
    have pd : Path G d (c-1) :=
      ⟨f.reverse.path.walk,fun i hi => f.reverse.path.edge i (by omega),
        fun i j ij hi => f.reverse.path.far i j ij (by omega)⟩
    have gd : gate G d (c-1) z :=
      ⟨f.reverse.first.1,fun i lo hi => f.reverse.first.2 i lo (by omega)⟩
    have ld := reverseBad lw (Nat.zero_le c)
    rw [Nat.sub_zero] at ld
    obtain ⟨t,j,tw,st,jc,lt⟩ := fromFull pc un pd gd sd ld
    have wt : G.Adj w t := (tw.resolve_left (fun eq => st 0 (by omega)
      (.inr (eq.symm ▸ wz)))).symm
    have gw : gate G (front z d) c w := by
      refine ⟨wz,?_⟩
      rintro (_|i) lo hi
      · omega
      exact sd i (by omega)
    have tu : ¬G.Adj t u := fun hit =>
      no (LongHoleCross.through pc hh left.path st gw wt hit.symm left.last left.miss)
    have rest (i) (lo : 1 ≤ i) (hi : i≤c-1) : ¬near G t (p i) := by
      rw [← step i lo (by omega)]
      have k := st (c-(i+1)+1) (by omega)
      change ¬near G t (q (c-(c-(i+1)))) at k
      rwa [Nat.sub_sub_self (by omega : i+1≤c)] at k
    have mt : marked G p c t :=
      ⟨_,_,left.path,(folds step z x).2.1,jc,lt,.inr (.inr st)⟩
    have xt := allx _ (stb.step ws hu (.inr wt.symm) tu rest mt)
    exact tu (fill pc np left st xt)
  have wu0 : G.Adj w (q 0) := h0.symm ▸ wu
  have wy := e.resolve_left (fun eq => sy 0 (by omega) (.inr (eq ▸ wu0)))
  exact ⟨w,wu0,LongHoleCross.through pc hh f.path sy ⟨wu0,sw⟩ wy zy f.last f.miss,sw,lw⟩

theorem exclude (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (stb : Closed G p c A) (hu : u∈A) (hy : y∈A)
    (allx : ∀ k∈A, G.Adj x k)
    {D : Set V} (f : Rim G c D q x z)
    (step : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (h0 : q 0=u)
    (sy : y∈safe G q c) (zy : G.Adj z y) (ly : bad G q y c 1) : False := by
  obtain ⟨w,wu,wz,sw,lw⟩ := LongHoleLive.forward pc hh un np stb hu hy allx f step h0 sy zy ly
  let d := front z (LongHoleRoom.back q c)
  have left : Rim G c D d x u := by
    have k := f.reverse.shift pc
    rw [show LongHoleRoom.back q c c=u by rw [LongHoleRoom.back,Nat.sub_self,h0]] at k
    exact k
  have useTail (t : V) (l : ∀ i, 2 ≤ i → i≤c → ¬near G t (q i)) :
      ∀ i, 1 ≤ i → i≤c-1 → ¬near G t (p i) := by
    intro i lo hi
    rw [← step i lo (by omega)]
    exact l _ (by omega) (by omega)
  rcases LongHoleLive.roll pc un np step f wu wz sw lw with
    ⟨t,mt,t0,t1,tx,tz,rest⟩|⟨r,t,j,_,_,r0,sr,lr,tr,st,jc,lt,t0,_⟩
  · have ty : ¬G.Adj t y := by
      intro hit
      have gy : gate G d c y := by
        refine ⟨zy.symm,?_⟩
        rintro (_|i) lo hi
        · omega
        exact sy (c-i) (by omega)
      have td : G.Adj t (d c) := by
        change G.Adj t (front z (LongHoleRoom.back q c) c)
        rw [show c=c-1+1 by omega]
        change G.Adj t (q (c-1+1-(c-1)))
        rwa [show c-1+1-(c-1)=1 by omega]
      have prior (i) (hi : i<c) : ¬near G t (d i) := by
        obtain _|i := i
        · exact tz
        exact rest (c-i) (by omega) (by omega)
      have yu : ¬G.Adj y u := fun e => sy 0 (by omega) (.inr (h0.symm ▸ e))
      have other : Rim G c (sites d y t c) d y t :=
        ⟨left.path,gy,td,prior,hit.symm,fun _ => Iff.rfl⟩
      let e := LongHoleRoom.back q c
      have pd : Path G e (c-1) :=
        ⟨f.reverse.path.walk,fun i hi => f.reverse.path.edge i (by omega),
          fun i j ij hi => f.reverse.path.far i j ij (by omega)⟩
      have gz : gate G e (c-1) z :=
        ⟨f.reverse.first.1,fun i lo hi => f.reverse.first.2 i lo (by omega)⟩
      have se : w∈safe G e (c-1) := fun i hi => sw (c-i) (by omega) (by omega)
      have ld := reverseBad lw (Nat.zero_le c)
      rw [Nat.sub_zero] at ld
      obtain ⟨k,j,kw,sk,jc,lk⟩ := fromFull pc un pd gz se ld
      have wk : G.Adj w k := (kw.resolve_left (fun eq => sk 0 (by omega)
        (.inr (eq.symm ▸ wz)))).symm
      have gw : gate G d c w := by
        refine ⟨wz,?_⟩
        rintro (_|i) lo hi
        · omega
        exact se i (by omega)
      have alt : Rim G c (sites d w u c) d w u :=
        ⟨left.path,gw,left.last,left.miss,h0 ▸ wu,fun _ => Iff.rfl⟩
      have ku := LongHolePlain.fill pc np alt sk wk
      have ky : ¬G.Adj k y := fun a' =>
        yu (LongHoleCross.through pc hh left.path sk gy a'.symm ku.symm left.last left.miss)
      have tk : ¬G.Adj t k := fun b' =>
        ky (LongHolePlain.fill pc np other.reverse (fun i _ => sk (c-i) (by omega)) b')
      have hs (i) (lo : 1 ≤ i) (hi : i ≤ c) : ¬near G k (q i) := by
        have s := sk (c-i+1) (by omega)
        change ¬near G k (q (c-(c-i))) at s
        rwa [Nat.sub_sub_self hi] at s
      have tail := useTail k (fun i lo hi => hs i (by omega) hi)
      have mk : marked G p c k :=
        ⟨_,_,left.path,(folds step z x).2.1,jc,lk,.inr (.inr sk)⟩
      have hk := stb.step hu hy (.inr ku) ky tail mk
      have tu : G.Adj t u := h0 ▸ t0
      exact tx (.inr (allx _ (stb.step hu hk (.inr tu) tk (useTail t rest) mt)).symm)
    have tu : G.Adj t u := h0 ▸ t0
    exact tx (.inr (allx _ (stb.step hu hy (.inr tu) ty (useTail t rest) mt)).symm)
  have gr : gate G q c r := by
    refine ⟨r0,?_⟩
    intro i lo hi
    have l := sr (c-i+1) (by omega)
    change ¬near G r (q (c-(c-i))) at l
    rwa [Nat.sub_sub_self hi] at l
  have ry : ¬G.Adj r y := by
    intro hit
    exact sr 0 (by omega)
      (.inr (LongHoleCross.through pc hh f.path sy gr hit zy f.last f.miss))
  have ru : G.Adj r u := h0 ▸ r0
  have mr : marked G p c r :=
    ⟨_,_,left.path,(folds step z x).2.1,le_rfl,lr,.inr (.inl rfl)⟩
  have mt : marked G p c t :=
    ⟨_,_,(left.shift pc).path,(folds step z x).2.2.1,jc,lt,.inr (.inr st)⟩
  have rs := stb.step hu hy (.inr ru) ry
    (useTail r (fun i lo hi => gr.2 i (by omega) hi)) mr
  have rest (i) (lo : 2 ≤ i) (hi : i≤c) : ¬near G t (q i) := by
    have l := st (c-i+1+1) (by omega)
    change ¬near G t (q (c-(c-i))) at l
    rwa [Nat.sub_sub_self hi] at l
  have tu : ¬G.Adj t u := fun e => t0 (.inr (h0.symm ▸ e))
  have xt := allx _ (stb.step rs hu (.inr tr) tu (useTail t rest) mt)
  exact st 0 (by omega) (.inr xt.symm)

end LongHoleLive

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleLive
set_option maxHeartbeats 2800000

theorem long_hole_unblocked_local_loss_persistence {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {R : Set V} {u v y x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (path : LongHolePair.Path G p (c-1))
    (stb : LongHoleLive.Closed G p c R) (hu : u∈R) (hy : y∈R)
    (allx : ∀ k∈R, G.Adj x k) (sx : LongHoleStock.tail G p c x)
    (l : LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c)
    (w : v∈LongHolePlain.options G c p x) (uv : G.Adj u v) :
    G.Adj y v := by
  by_contra no
  obtain ⟨v1,xv,tail⟩ := w
  let q := front u (front v (fun i => p (i+1)))
  have hq : Path G q c := by
    refine ⟨frontLine uv (frontLine v1 (fun i => path.walk (i+1))),?_,?_⟩
    · rintro (_|(_|i)) hi
      · exact uv
      · exact v1
      exact path.edge (i+1) (by omega)
    rintro (_|(_|i)) (_|(_|j)) lo hi <;> try omega
    · exact stb.clear hu (j+1) (by omega)
    · exact tail (j+1) (by omega) (by omega)
    exact path.far (i+1) (j+1) (by omega) (by omega)
  have yv : ¬near G y v :=
    fun t => no (t.resolve_left (fun e => stb.clear hy 1 (by omega) (.inr (e.symm ▸ v1))))
  have yu : ¬near G y u := by
    intro e
    apply l
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    change near G y (front u (fun i => p (i+1)) (pos c 0))
    rw [pos,if_pos (by omega)]
    exact e
  have sy : y∈safe G q c := by
    rintro (_|(_|i)) hi
    · exact yu
    · exact yv
    exact stb.clear hy (i+1) (by omega)
  have ly : bad G q y c 1 := by
    have eq : LongHoleRoom.roster c 1 q =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      rw [LongHoleRoom.roster,LongHoleRoom.roster,pos,pos,if_pos i.isLt]
      rcases i with ⟨_|i,hi⟩
      · rfl
      rw [if_neg (by dsimp;omega)]
      rfl
    rwa [bad,eq]
  have gx : gate G q c x := by
    refine ⟨allx _ hu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xv
    exact sx (i+1) (by omega) (by omega)
  have step (i) (lo : 1 ≤ i) (_hi : i<c) : q (i+1)=p i := by
    cases i with
    | zero => omega
    | succ i => rfl
  have xy := allx y hy
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region sy G
  have last (v) (hv : v∈safe G q (c-1)) (vc : near G v (q c)) : G.Adj v (q c) := by
    apply vc.resolve_left
    intro e
    have edge := hq.edge (c-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤c)] at edge
    exact hv (c-1) le_rfl (.inr (e.symm ▸ edge.symm))
  have rest (v) (hv : v∈safe G q c) : LongHoleStock.tail G p c v := by
    intro i lo hi
    rw [← step i lo (by omega)]
    exact hv (i+1) (by omega)
  have get : ∃ z t, t∈T ∧ G.Adj z t ∧ G.Adj z (q c) ∧ ∀ i, i<c → ¬near G z (q i) := by
    obtain ⟨r,ry,lr,miss⟩ := align hq.walk le_rfl ly
    have sr : r∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
    by_cases m : near G r (q c)
    · exact ⟨r,y,yt,ry.resolve_left (fun e => sy c le_rfl (e ▸ m)),last r sr m,
        fun i hi => sr i (by omega)⟩
    have qr : r∈safe G q c := by
      intro i hi
      rcases hi.lt_or_eq with lt|rfl
      · exact sr i (by omega)
      exact m
    have rt := ry.elim (fun e => show r∈T from e.symm ▸ yt) (fun w => cl _ yt _ qr w.symm)
    have mr : marked G p c r :=
      ⟨_,_,hq,(folds step x x).1,le_rfl,lr,.inr (.inl rfl)⟩
    have ar := stb.step hy hu ry (fun e => qr 0 (by omega) (.inr e)) (rest r qr) mr
    have first : Path G q (c-1) :=
      ⟨hq.walk,fun i hi => hq.edge i (by omega),fun i j ij hj => hq.far i j ij (by omega)⟩
    have gt : gate G q (c-1) x := ⟨gx.1,fun i lo hi => gx.2 i lo (by omega)⟩
    obtain ⟨t,j,tr,st,jc,lt⟩ := fromFull pc un first gt sr lr
    have tp := dropSafe pc st
    have edge := tr.resolve_left (fun e => st 0 (by omega) (.inr (e.symm ▸ (allx r ar).symm)))
    by_cases seen : near G t (q c)
    · exact ⟨t,r,rt,edge,last t tp seen,fun i hi => tp i (by omega)⟩
    have qt : t∈safe G q c := by
      intro i hi
      rcases hi.lt_or_eq with a|rfl
      · exact tp i (by omega)
      exact seen
    have mt : marked G p c t :=
      ⟨_,_,pushPath pc first gt,(folds step x x).2.2.2,jc,lt,.inr (.inr st)⟩
    have mem := stb.step ar hu tr (fun e => qt 0 (by omega) (.inr e)) (rest t qt) mt
    exact (st 0 (by omega) (.inr (allx t mem).symm)).elim
  obtain ⟨z,t,ht,zt,zc,miss⟩ := get
  have xz := LongHoleRoom.cross pc hh hq gx yt xy sub conn ht zt.symm zc miss
  have hz : Rim G c (sites q x z c) q x z :=
    ⟨hq,gx,zc,miss,xz,fun _ => Iff.rfl⟩
  have zy := (LongHolePlain.fill pc np hz sy xy).symm
  exact LongHoleLive.exclude pc hh un np stb hu hy allx hz step rfl sy zy ly

import AFTD.Prelude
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
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesAvoidedHole
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_full_region_forces_front_miss

Topic: graphs   Node: f5c918606b23

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three, a finite simple graph with no hole longer than c+3, no outside vertex with exactly one neighbor on an induced (c+3)-cycle and no stopped full line. Fix an induced path P of c sites and a minimum full losing region S off its closed neighborhood, with a loss in S against all of P and a private entrance at the first site touching S. For the given full losing position there is a private entrance at the prescribed first site touching S which is not adjacent to the robber.
-/

namespace LongHoleFront
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S H : Set V} {x y u v a b r z : V}
set_option maxHeartbeats 2200000


theorem cycle (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (bs : base G c S) (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c)
    (ga : gate G p (c-1) a) (ar : G.Adj a r) :
    ∃ b, Rim G c (sites (front a p) r b c) (front a p) r b := by
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have rx := (e.resolve_left (fun eq => s 0 (by omega) (.inr (eq.symm ▸ ar.symm)))).symm
  have xs := rm.closed _ hr _ (dropSafe pc s) rx
  obtain ⟨T,xt,t⟩ := getBranch pc rm ga hr ar xs s jc l
  obtain ⟨b,m,d,hm,bm⟩ := LongHoleFork.opposite pc bs t
  have out : r∉T := fun rt => t.room.outside rt 0 (by omega) (.inr ar.symm)
  have br := (LongHoleFork.wall pc hh t d hm bm xt hr rx out).2
  refine ⟨b,t.room.path,⟨ar.symm,?_⟩,d.1,d.2,br.symm,fun _ => Iff.rfl⟩
  rintro (_|i) lo hi
  · omega
  exact rm.outside hr i (by omega)

omit [Fintype V] [DecidableRel G.Adj] in
theorem moduleStep (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (h : Rim G c H (front a p) r b)
    (hu : u∈centers G S a b) (hy : y∈centers G S a b)
    (hx : x∈S) (xu : G.Adj x u) (xy : ¬G.Adj x y) :
    x∈centers G S a b := by
  have sk := rm.outside hx
  have hu' := LongHoleUp.center h (rm.outside hu.1) hu.2.1 hu.2.2
  have hy' := LongHoleUp.center h (rm.outside hy.1) hy.2.1 hy.2.2
  have xa : G.Adj x a := by
    by_contra no
    have s := extendSafe (a:=a) pc sk (fun e => no (e.resolve_left (fun eq =>
      sk 0 (by omega) (.inr (eq.symm ▸ h.path.edge 0 (by omega))))))
    have xb := LongHolePlain.fill pc np hu' s xu.symm
    exact xy (LongHolePlain.fill pc np hy'.reverse (fun i _ => s (c-i) (by omega)) xb.symm)
  refine ⟨hx,xa,?_⟩
  by_contra no
  exact xy (LongHolePlain.pull pc np hy' sk xa (fun e => no (e.resolve_left (fun eq =>
    xy (eq.symm ▸ hy'.link.symm)))))


theorem protect (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (sm : LongHoleUp.covers G c p S r)
    (hr : r∈S) (h : Rim G c H (front a p) r b)
    {T : Set V} (t : Branch G c S T p a) (xt : x∈T) (xb : G.Adj x b)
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
  have fr := sm f gf ⟨w,br.sub hw,fw⟩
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

theorem visit (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (sm : LongHoleUp.covers G c p S r) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (h : Rim G c H (front a p) r b) :
    ∃ x∈S, x∈safe G (front a p) c ∧ G.Adj x r ∧ G.Adj x b ∧
      (∃ j, 0<j ∧ bad G (front a p) x c j) ∧
      ∀ u y, G.Adj u b → y∈S → ¬G.Adj y a →
        bad G (front u (fun i => p (i+1))) y c c → ¬G.Adj x y := by
  have ga : gate G p (c-1) a := by
    refine ⟨h.path.edge 0 (by omega),?_⟩
    intro i lo hi
    exact h.path.far 0 (i+1) (by omega) (by omega)
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xr := e.resolve_left (fun eq => s 0 (by omega) (.inr (eq.symm ▸ h.first.1)))
  have hx := rm.closed _ hr _ (dropSafe pc s) xr.symm
  have xb := LongHolePlain.fill pc np h s xr.symm
  obtain ⟨T,xt,t⟩ := getBranch pc rm ga hr h.first.1.symm hx s jc l
  have guardT := protect pc hh un np bs sm hr h t xt xb
  have wins (z) (hz : z∈T) :
      CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back (front a p) c)) z := by
    by_contra losing
    have eq : LongHoleRoom.roster c c (LongHoleRoom.back (front a p) c) =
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
  have pj : 0<j := by
    by_contra nj
    rw [show j=0 by omega] at l
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    unfold bad at l
    rw [eq] at l
    exact guardT x xt l
  refine ⟨x,hx,s,xr,xb,⟨j,pj,l⟩,?_⟩
  intro u y ub hy no ly xy
  have sy := extendSafe (a:=a) pc (rm.outside hy) (fun e => no (e.resolve_left (fun eq =>
    rm.outside hy 0 (by omega) (.inr (eq.symm ▸ ga.1)))))
  have yt := t.room.closed _ xt _ sy xy
  have guard := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
    (reverseRoom t.room) t.conn (endGate h.last h.miss) xt xb.symm wins).2 y yt
  exact LongHoleStock.pivot pc ub ly guard


theorem contradiction (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (sm : LongHoleUp.covers G c p S r) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c)
    {g : V} (gg : gate G p (c-1) g) (hz : z∈S) (gz : G.Adj g z) : False := by
  classical
  let L (n : ℕ) := ∃ (a b : V), Rim G c (sites (front a p) r b c) (front a p) r b ∧
    (centers G S a b).ncard = n
  have start : ∃ n, L n := by
    obtain ⟨b,hb⟩ := cycle pc hh un bs rm hr k gg (sm g gg ⟨z,hz,gz⟩)
    exact ⟨_,g,b,hb,rfl⟩
  obtain ⟨a,b,h,mn⟩ := Nat.find_spec start
  have ga : gate G p (c-1) a := by
    refine ⟨h.path.edge 0 (by omega),?_⟩
    intro i lo hi
    exact h.path.far 0 (i+1) (by omega) (by omega)
  obtain ⟨x,hx,s,xr,xb,⟨j,pj,l⟩,deny⟩ := visit pc hh un np bs sm rm hr k h
  let A := {u | LongHoleUp.core G c p S r u}
  have ne : A.Nonempty := by
    refine ⟨r,hr,?_⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  have asub : A ⊆ S := fun _ w => w.1
  have cu (u) (au : u∈A) : LongHoleUp.covers G c p S u := by
    rintro v gv ⟨t,ht,vt⟩
    obtain ⟨b',f⟩ := cycle pc hh un bs rm hr k gv (sm v gv ⟨t,ht,vt⟩)
    exact (au.2 f).1.symm
  have stb : LongHoleStock.Stable G p c A := by
    refine ⟨fun _ w => rm.outside (asub w),?_⟩
    intro i j t hi hj ti tj rest
    rcases ti with eq|edge
    · exact eq.symm ▸ hi
    exact LongHoleShadow.growCore pc np rm (cu j hj) hi hj edge tj rest
  have cycle (u) (au : u∈A) :=
    LongHoleUp.center h (rm.outside au.1) (au.2 h).1 (au.2 h).2
  have reply (u) (au : u∈A) :
      ∃ y∈A, bad G (front u (fun i => p (i+1))) y c c := by
    have xu := LongHolePlain.fill pc np (cycle u au).reverse (fun i _ => s (c-i) (by omega)) xb.symm
    obtain ⟨y,yx,yu,rest,ly⟩ := LongHoleStock.push pc (cycle u au) pj l xu
    have sy : y∈safe G p (c-1) := by
      intro i hi hit
      by_cases zero : i=0
      · subst i
        have gy : gate G p (c-1) y :=
          ⟨hit.resolve_left (fun eq => rm.outside hx 0 hi (.inr (eq ▸ yx.symm))),rest⟩
        exact yu (.inr (cu u au y gy ⟨x,hx,yx⟩))
      exact rest _ (by omega) hi hit
    have hy := rm.closed _ hx _ sy yx.symm
    refine ⟨y,⟨hy,?_⟩,ly⟩

    have inC {K : Set V} {a' b' : V} (f : Rim G c K (front a' p) r b')
        (ya : G.Adj y a') : G.Adj y a' ∧ G.Adj y b' := by
      have fu := LongHoleUp.center f (rm.outside au.1) (au.2 f).1 (au.2 f).2
      refine ⟨ya,?_⟩
      by_contra no
      exact yu (.inr (LongHolePlain.pull pc np fu sy ya (fun e => no (e.resolve_left
        (fun eq => yu (.inr (eq.symm ▸ fu.link.symm)))))))
    have ya : G.Adj y a := Classical.byContradiction fun no =>
      deny u y (au.2 h).2 hy no ly yx.symm
    have yc : y∈centers G S a b := ⟨hy,inC h ya⟩
    intro K a' b' f
    apply inC f
    by_contra no
    obtain ⟨w,hw,sw,wr,wb,_,ban⟩ := visit pc hh un np bs sm rm hr k f
    have fy := LongHoleUp.center f (rm.outside au.1) (au.2 f).1 (au.2 f).2
    have wy := ban u y fy.link hy no ly
    have wc := moduleStep pc np rm h ⟨hr,h.first.1,h.link⟩ yc hw wr wy
    have safeY := extendSafe (a:=a') pc sy (fun e => no (e.resolve_left (fun eq =>
      sy 0 (by omega) (.inr (eq.symm ▸ f.path.edge 0 (by omega))))))
    have sub : centers G S a' b' ⊆ centers G S a b := by
      intro t ht
      have ft := LongHoleUp.center f (rm.outside ht.1) ht.2.1 ht.2.2
      have tw := (LongHolePlain.fill pc np ft.reverse (fun i _ => sw (c-i) (by omega)) wb.symm).symm
      apply moduleStep pc np rm h wc yc ht.1 tw
      intro ty
      have yb := LongHolePlain.fill pc np ft safeY ty
      exact yu (.inr (LongHolePlain.fill pc np fy.reverse (fun i _ => safeY (c-i) (by omega)) yb.symm))
    have le : (centers G S a b).ncard ≤ (centers G S a' b').ncard :=
      mn.le.trans (Nat.find_min' start ⟨a',b',⟨f.path,f.first,f.last,f.miss,f.link,fun _ => Iff.rfl⟩,rfl⟩)
    have eq := Set.eq_of_subset_of_ncard_le sub le
    exact no (show y∈centers G S a' b' from eq.symm ▸ yc).2.1
  obtain ⟨u,au,g,⟨out,rest,v,hv,vg⟩,miss⟩ :=
    long_hole_unblocked_growth_forces_exit pc hh un np bs Set.Subset.rfl asub rm.path ga
      rm.outside stb ne cycle hx pj l reply
  have g0 : G.Adj g (p 0) := by
    by_contra no
    apply out
    apply rm.closed _ hv _ _ vg
    intro i hi
    by_cases zero : i=0
    · subst i
      exact fun e => no (e.resolve_left (fun eq => rm.outside hv 0 hi (.inr (eq ▸ vg))))
    exact rest i (by omega) hi
  exact miss (cu u au g ⟨g0,rest⟩ ⟨v,hv,vg.symm⟩)

end LongHoleFront

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 1500000

theorem long_hole_unblocked_full_region_forces_front_miss {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r t : V}
    (bs : LongHoleFork.base G c S)
    (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (ht : t∈S) (at' : G.Adj a t) :
    ∃ g z, z∈S ∧ G.Adj g z ∧ ¬G.Adj g r ∧ LongHoleRoom.gate G p (c-1) g := by
  by_contra no
  refine LongHoleFront.contradiction pc hh un np bs ?_ rm hr l ga ht at'
  rintro g gg ⟨z,hz,gz⟩
  exact Classical.byContradiction fun e => no ⟨g,z,hz,gz,e,gg⟩

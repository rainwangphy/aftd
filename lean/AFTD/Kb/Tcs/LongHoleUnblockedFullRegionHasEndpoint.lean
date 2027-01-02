import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumEndpointAttack
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthForcesExit
import AFTD.Kb.Tcs.LongHoleFullRegionUncoveredExit
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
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
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesAvoidedHole

/-!
# long_hole_unblocked_full_region_has_endpoint

Topic: graphs   Node: d0054c8d0d14

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite graph fix c at least three and suppose there are no holes longer than c+3, no vertex outside an induced (c+3)-cycle with exactly one neighbor on it, and no stopped full line. Take a connected minimum full losing region S off a path of c sites with a full losing robber in S and a private entrance at the first site touching S. There is a connected proper subregion R inside S off a path of c+1 sites carrying a loss against its first c sites. The subregion can be chosen minimal among all such regions allowing different paths. The initial entrance is allowed to see the robber.
-/

namespace LongHoleOuter
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S H : Set V} {x y u v a b r z : V}
set_option maxHeartbeats 2200000

theorem universal (pc : 3≤c) (sm : LongHoleEnd.minimal G c S)
    (rm : Room G p S (c-1)) (hr : r∈S) (k : bad G p r c c) :
    LongHoleUp.covers G c p S r := by
  rintro g ga ⟨z,hz,gz⟩
  by_contra no
  obtain ⟨R,sub,pr,w,_⟩ := LongHoleEnd.get pc rm hr k ga hz gz no
  exact pr (Set.Subset.antisymm sub (sm R sub w))

theorem guards (pc : 3≤c) (_hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (sm : LongHoleEnd.minimal G c S)
    (bs : base G c S) (_cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (w : LongHoleUp.core G c p S r u) :
    LongHoleUp.covers G c p S u := by
  rintro g ga ⟨z,hz,gz⟩
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xs : x∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => rm.closed _ hr _ (dropSafe pc s) d.symm)
  obtain ⟨T,_,t⟩ := getBranch pc rm ga hz gz xs s jc l
  obtain ⟨b,m,d,hm,bm⟩ := LongHoleFork.opposite pc bs t
  have gr := LongHoleOuter.universal pc sm rm hr k g ga ⟨z,hz,gz⟩
  have br := LongHoleOuter.universal pc sm (reverseRoom rm) hr
    (LongHoleSquare.turn k) b (d.gateBack pc) ⟨m,t.sub hm,bm⟩
  have gateR : gate G (front g p) c r := by
    refine ⟨gr.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hr i (by omega)
  have h : Rim G c (sites (front g p) r b c) (front g p) r b :=
    ⟨t.room.path,gateR,d.1,d.2,br.symm,fun _ => Iff.rfl⟩
  exact (w.2 h).1.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem moveGate {g : V} (pc : 3≤c) (h : Rim G c H (front a p) u b)
    (ug : near G u g) (l : bad G (front u (fun i => p (i+1))) y c c)
    (win : ∀ C : Fin c → V, (∀ i, near G (C i)
      (LongHoleRoom.roster c c (front g (front b (LongHoleRoom.back (front a p) c))) i)) →
        CopsCanWinFrom G c C y) : False := by
  let q := front b (LongHoleRoom.back (front a p) c)
  let s := front u (fun i => p (i+1))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c c s (σ i)
  have first (i : Fin c) (hi : i.val=0) : D i=u := by
    change s (pos c (f i).val) = u
    rw [pos,if_pos (f i).isLt,show (f i).val=0 from if_pos hi]; rfl
  have rest (i : Fin c) (hi : 0 < i.val) : D i=p (c-i.val) := by
    change s (pos c (f i).val) = _
    rw [pos,if_pos (f i).isLt,show (f i).val=c-i.val from if_neg hi.ne']
    generalize he : c-i.val = t
    cases t with
    | zero => omega
    | succ t => rfl
  have same (i : Fin c) (hi : 0 < i.val) : D i=q i.val := by
    rw [rest i hi,show i.val=i.val-1+1 by omega]
    change p (c-(i.val-1+1)) = front a p (c-(i.val-1))
    rw [show c-(i.val-1)=c-(i.val-1+1)+1 by omega]; rfl
  apply l
  suffices v : CopsCanWinFrom G c D y by
    simpa only [D,Equiv.apply_symm_apply] using Op606Triangle.reindex σ.symm v
  apply win D
  intro i
  change near G (D i) (front g q (pos c i.val))
  rw [pos,if_pos i.isLt]
  by_cases zero : i.val=0
  · rw [first i zero,zero]
    exact ug
  rw [same i (by omega),show i.val=i.val-1+1 by omega]
  exact flip ((h.reverse.shift pc).path.walk _)

theorem seek (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (sm : LongHoleEnd.minimal G c S)
    (rm : Room G p S (c-1)) (h : Rim G c H (front a p) u b)
    (hu : u∈S) (hx : x∈S) (hy : y∈S) (xu : G.Adj x u) (yx : G.Adj y x)
    (l : bad G (front u (fun i => p (i+1))) y c c) : G.Adj y b := by
  by_contra no
  let d := front b (LongHoleRoom.back (front a p) c)
  have wrap (s : V) (hs : s∈S) (i : ℕ) (lo : 1 ≤ i) (hi : i≤c) :
      ¬near G s (d i) := by
    obtain _|i := i
    · omega
    change ¬near G s (front a p (c-i))
    rw [show c-i=c-i-1+1 by omega]
    exact rm.outside hs _ (by omega)
  have bc : G.Adj b (p (c-1)) := by
    have hh' := h.last
    rw [show c=c-1+1 by omega] at hh'
    exact hh'
  have sy : y∈safe G d c := by
    rintro (_|i) hi
    · exact fun e => no (e.resolve_left (fun eq => rm.outside hy (c-1) (by omega) (.inr
        (by rw [show y=b from eq]; exact bc))))
    exact wrap y hy _ (by omega) hi
  obtain ⟨T,yt,sub,cl,ct⟩ := HolePacking.region sy G
  have outside : T ⊆ safe G p (c-1) := by
    intro s hs i hi
    have w := sub hs (c-i) (by omega)
    change ¬near G s (front b (LongHoleRoom.back (front a p) c) (c-i)) at w
    rw [show c-i=c-i-1+1 by omega] at w
    change ¬near G s (front a p (c-(c-i-1))) at w
    rwa [show c-(c-i-1)=i+1 by omega] at w
  have ts := LongHoleSquare.sealSubset rm.closed outside ct yt hy
  have room : Room G d T c := ⟨(h.reverse.shift pc).path,sub,cl⟩
  have impossible (g t) (hg : g∈S) (gb : G.Adj g b) (ht : t∈T)
      (gt : G.Adj g t) (ug : near G u g) : False := by
    have wins (s) (hs : s∈T) :
        CopsCanWinFrom G c (LongHoleRoom.roster c c d) s := by
      by_contra k
      exact sub (sm T ts ⟨ct,d,room,s,hs,k⟩ hu) 0 (by omega) (.inr h.link)
    have gd : gate G d c g := ⟨gb,wrap g hg⟩
    have m := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
      room ct gd ht gt wins).2 y yt
    exact LongHoleOuter.moveGate pc h ug l m
  by_cases xb : G.Adj x b
  · exact impossible x y hx xb yt yx.symm (.inr xu.symm)
  have sx : x∈safe G d c := by
    rintro (_|i) hi
    · exact fun e => xb (e.resolve_left (fun eq => rm.outside hx (c-1) (by omega) (.inr
        (by rw [show x=b from eq]; exact bc))))
    exact wrap x hx _ (by omega) hi
  exact impossible u x hu h.link (cl _ yt _ sx yx) xu.symm (.inl rfl)

theorem contradiction (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (cs : (G.induce S).Connected)
    (sm : LongHoleEnd.minimal G c S) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c)
    (ga : gate G p (c-1) a) (hz : z∈S) (az : G.Adj a z) : False := by
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have hx : x∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => rm.closed _ hr _ (dropSafe pc s) d.symm)
  obtain ⟨T,xt,t⟩ := getBranch pc rm ga hz az hx s jc l
  obtain ⟨b,m,d,hm,bm⟩ := LongHoleFork.opposite pc bs t
  have gr := LongHoleOuter.universal pc sm rm hr k a ga ⟨z,hz,az⟩
  have br := LongHoleOuter.universal pc sm (reverseRoom rm) hr
    (LongHoleSquare.turn k) b (d.gateBack pc) ⟨m,t.sub hm,bm⟩
  have gateR : gate G (front a p) c r := by
    refine ⟨gr.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hr i (by omega)
  have h : Rim G c (sites (front a p) r b c) (front a p) r b :=
    ⟨t.room.path,gateR,d.1,d.2,br.symm,fun _ => Iff.rfl⟩
  have pj : 0<j := by
    by_contra nj
    rw [show j=0 by omega] at l
    have rl := reverseBad l (Nat.zero_le c)
    rw [Nat.sub_zero] at rl
    have st := sm T t.sub ⟨t.conn,_,reverseRoom t.room,
      x,xt,rl⟩
    exact t.proper (Set.Subset.antisymm t.sub st)
  have xr := e.resolve_left (fun eq => s 0 (by omega) (.inr (eq.symm ▸ gr.symm)))
  have xb := LongHolePlain.fill pc np h s xr.symm
  let A := {u | LongHoleUp.core G c p S r u}
  have ne : A.Nonempty := by
    refine ⟨r,hr,?_⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  have asub : A ⊆ S := fun _ w => w.1
  have cu (u) (au : u∈A) := LongHoleOuter.guards pc hh un sm bs cs rm hr k au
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
    intro K a' b' f
    have fu := LongHoleUp.center f (rm.outside au.1) (au.2 f).1 (au.2 f).2
    have yb := LongHoleOuter.seek pc hh un np sm rm fu au.1 hx hy xu yx ly
    refine ⟨?_,yb⟩
    by_contra no
    have offy : y∈safe G (front a' p) c := by
      rintro (_|i) hi
      · exact fun e => no (e.resolve_left (fun eq => sy 0 (by omega)
          (.inr (eq.symm ▸ f.path.edge 0 (by omega)))))
      exact sy _ (by omega)
    exact yu (.inr (LongHolePlain.fill pc np fu.reverse (fun i _ => offy (c-i) (by omega)) yb.symm))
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

end LongHoleOuter

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 1500000

theorem long_hole_unblocked_full_region_has_endpoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r t : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (ht : t∈S) (at' : G.Adj a t) :
    ∃ R ⊆ S, R ≠ S ∧ LongHoleEnd.endRoom G c R ∧ LongHoleEnd.minimal G c R := by
  classical
  have neg : ¬LongHoleEnd.minimal G c S := fun sm => LongHoleOuter.contradiction pc hh un np bs cs sm rm hr l ga ht at'
  unfold LongHoleEnd.minimal at neg
  push Not at neg
  obtain ⟨U,us,eu,small⟩ := neg
  let P (n : ℕ) := ∃ R ⊆ U, LongHoleEnd.endRoom G c R ∧ R.ncard=n
  have ex : ∃ n, P n := ⟨_,U,Set.Subset.rfl,eu,rfl⟩
  obtain ⟨R,sub,good,eq⟩ := Nat.find_spec ex
  refine ⟨R,sub.trans us,fun e => small (e ▸ sub),good,?_⟩
  intro X xs h
  have le : R.ncard ≤ X.ncard := eq.le.trans (Nat.find_min' ex ⟨X,xs.trans sub,h,rfl⟩)
  exact (Set.eq_of_subset_of_ncard_le xs le).symm.subset

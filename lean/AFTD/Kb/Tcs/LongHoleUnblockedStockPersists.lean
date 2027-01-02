import AFTD.Prelude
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
# long_hole_unblocked_stock_persists

Topic: graphs   Node: fd4806d268f8

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three, a finite graph with no hole longer than c+3 and no outside vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. Write p for an induced path on c sites indexed from zero. Let A lie in a set R within a minimum full losing region S. Every member of A is clear of p. Suppose A is closed under taking a neighbor of one member that misses another and sites 1 through c−1. Take u,y in A such that the roster u,p(1),...,p(c−1) loses at y. Assume a neighbor of R missing u and those same sites stays in R. Let x see all of A and miss those sites. Any neighbor of u seeing p(1) and missing x and sites 2 through c−1 must see y as well.
-/

namespace LongHoleStock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S R A : Set V} {x y u v z : V}
set_option maxHeartbeats 2400000

def tail (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (k : V) : Prop :=
  ∀ i, 1 ≤ i → i≤c-1 → ¬near G k (p i)

structure Stable (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (A : Set V) : Prop where
  clear : ∀ ⦃k⦄, k∈A → k∈safe G p (c-1)
  step : ∀ ⦃i j k⦄, i∈A → j∈A → near G k i → ¬G.Adj k j → tail G p c k → k∈A

theorem forward (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (stb : Stable G p c A) (hu : u∈A) (hy : y∈A)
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
    have ws := stb.step hy hu e no off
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
    obtain ⟨t,j,tw,st,_,_⟩ := fromFull pc un pd gd sd ld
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
    have xt := allx _ (stb.step ws hu (.inr wt.symm) tu rest)
    exact tu (fill pc np left st xt)
  have wu0 : G.Adj w (q 0) := h0.symm ▸ wu
  have wy := e.resolve_left (fun eq => sy 0 (by omega) (.inr (eq ▸ wu0)))
  exact ⟨w,wu0,LongHoleCross.through pc hh f.path sy ⟨wu0,sw⟩ wy zy f.last f.miss,sw,lw⟩

theorem exclude (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (stb : Stable G p c A) (hu : u∈A) (hy : y∈A)
    (allx : ∀ k∈A, G.Adj x k)
    {D : Set V} (f : Rim G c D q x z)
    (step : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (h0 : q 0=u)
    (sy : y∈safe G q c) (zy : G.Adj z y) (ly : bad G q y c 1) : False := by
  obtain ⟨w,wu,wz,sw,lw⟩ := forward pc hh un np stb hu hy allx f step h0 sy zy ly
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
  rcases roll_or_blank pc un np f wu wz sw lw with
    ⟨t,t0,t1,tx,tz,rest⟩|⟨r,t,j,_,_,r0,sr,_,tr,st,_,_,t0,_⟩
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
      obtain ⟨k,j,kw,sk,_,_⟩ := fromFull pc un pd gz se ld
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
      have hk := stb.step hu hy (.inr ku) ky tail
      have tu : G.Adj t u := h0 ▸ t0
      exact tx (.inr (allx _ (stb.step hu hk (.inr tu) tk (useTail t rest))).symm)
    have tu : G.Adj t u := h0 ▸ t0
    exact tx (.inr (allx _ (stb.step hu hy (.inr tu) ty (useTail t rest))).symm)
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
  have rs := stb.step hu hy (.inr ru) ry
    (useTail r (fun i lo hi => gr.2 i (by omega) hi))
  have rest (i) (lo : 2 ≤ i) (hi : i≤c) : ¬near G t (q i) := by
    have l := st (c-i+1+1) (by omega)
    change ¬near G t (q (c-(c-i))) at l
    rwa [Nat.sub_sub_self hi] at l
  have tu : ¬G.Adj t u := fun e => t0 (.inr (h0.symm ▸ e))
  have xt := allx _ (stb.step rs hu (.inr tr) tu (useTail t rest))
  exact st 0 (by omega) (.inr xt.symm)

end LongHoleStock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_stock_persists {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {S R A : Set V} {x y u v : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (rs : R ⊆ S) (ar : A ⊆ R)
    (path : LongHolePair.Path G p (c-1))
    (stb : LongHoleStock.Stable G p c A) (hu : u∈A) (hy : y∈A)
    (sealed : ∀ ⦃s t⦄, s∈R → G.Adj s t → ¬G.Adj t u → LongHoleStock.tail G p c t → t∈R)
    (allx : ∀ k∈A, G.Adj x k)
    (sx : LongHoleStock.tail G p c x)
    (l : LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c)
    (w : v∈LongHolePlain.options G c p x) (uv : G.Adj u v) : G.Adj y v := by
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
  have keep : HolePacking.sealed G (safe G q c) R := by
    intro s hs t ht adj
    refine sealed hs adj (fun e => ht 0 (by omega) (.inr e)) ?_
    intro i lo hi
    rw [← step i lo (by omega)]
    exact ht (i+1) (by omega)
  have tr := LongHoleSquare.sealSubset keep sub conn yt (ar hy)
  have pr : T ≠ S := by
    intro e
    exact sub (show u∈T from e.symm ▸ rs (ar hu)) 0 (by omega) (.inl rfl)
  have tq : Room G q T c := ⟨hq,sub,cl⟩
  obtain ⟨z,t,ht,zt,zc,miss⟩ := LongHoleEnd.rear pc bs (tr.trans rs) pr tq yt ly
  have xz := LongHoleRoom.cross pc hh hq gx yt xy sub conn ht zt.symm zc miss
  have hz : Rim G c (sites q x z c) q x z :=
    ⟨hq,gx,zc,miss,xz,fun _ => Iff.rfl⟩
  have zy := (LongHolePlain.fill pc np hz sy xy).symm
  exact LongHoleStock.exclude pc hh un np stb hu hy allx hz step rfl sy zy ly

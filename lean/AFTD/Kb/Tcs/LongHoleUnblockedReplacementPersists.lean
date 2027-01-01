import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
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
# long_hole_unblocked_replacement_persists

Topic: graphs   Node: 74b955c13130

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Fix c at least three in a finite graph with no hole longer than c+3, no blocked full path, no pendant on a hole of length c+3 and no prism of path lengths c, one and one. Let S be a minimum full region outside the closed neighborhood of a c-site path P. Two vertices u,y in S see all first-site entrances touching S. Both close the path a,P,b into induced cycles. Suppose x misses the closed neighborhood of P and b, and sees a,u. The robber at y survives guards on u and sites one through c minus one of P, numbered from zero. Every neighbor v of u adjacent to site one, outside the closed neighborhood of x and sites two through c minus one, is adjacent to y.
-/

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem off (pc : 3≤c) (s : x∈safe G p (c-1)) (xb : ¬near G x b) :
    x ∈ safe G (front b (LongHoleRoom.back (front a p) c)) c := by
  rintro (_|i) hi
  · exact xb
  change ¬near G x (front a p (c-i))
  rw [show c-i=c-1-i+1 by omega]
  exact s _ (by omega)

omit [Fintype V] [DecidableRel G.Adj] in
theorem pull (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H (front a p) u b)
    (sx : x∈safe G p (c-1)) (xa : G.Adj x a) (xb : ¬near G x b) : G.Adj x u := by
  have d := h.reverse.shift pc
  have ax : G.Adj (front a p (c-c)) x := by rw [Nat.sub_self]; exact xa.symm
  exact fill pc np d.reverse (fun i _ => off pc sx xb (a:=a) (c-i) (by omega)) ax

omit [Fintype V] [DecidableRel G.Adj] in
theorem carry (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (h : Rim G c H (front a p) u b)
    (g : Rim G c K (front a p) y b) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u)
    (sx : x∈safe G p (c-1)) (xa : G.Adj x a) (xb : ¬near G x b)
    (ry : near G r y) (ru : ¬G.Adj r u)
    (rest : ∀ i, 1 ≤ i → i≤c-1 → ¬near G r (p i)) :
    r∈S ∧ Rim G c (sites (front a p) r b c) (front a p) r b ∧ G.Adj x r := by
  have sr : r∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have d := ry.resolve_left (fun eq => rm.outside hy 0 hi (eq ▸ e))
      have gateR : gate G p (c-1) r :=
        ⟨e.resolve_left (fun eq => rm.outside hy 0 hi (.inr (eq ▸ d.symm))),rest⟩
      exact ru (cu r gateR ⟨y,hy,d⟩)
    exact rest i (by omega) hi e
  have ra : G.Adj r a := by
    by_contra no
    have s : r∈safe G (front a p) c := by
      rintro (_|i) hi
      · exact fun e => no (e.resolve_left (fun eq => sr 0 (by omega)
          (.inr (eq.symm ▸ h.path.edge 0 (by omega)))))
      exact sr _ (by omega)
    have rb := fill pc np g s (ry.resolve_left (fun eq => no (eq.symm ▸ g.first.1))).symm
    exact ru (fill pc np h.reverse (fun i _ => s (c-i) (by omega)) rb.symm)
  have rb : G.Adj r b := by
    by_contra no
    exact ru (pull pc np h sr ra (fun e => no (e.resolve_left (fun eq =>
      ru (eq.symm ▸ h.link.symm)))))
  have kr := LongHoleUp.center h sr ra rb
  exact ⟨ry.elim (fun eq => eq.symm ▸ hy) (fun e => rm.closed _ hy _ sr e.symm),
    kr,pull pc np kr sx xa xb⟩

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem strong (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (h : Rim G c H (front a p) u b)
    (g : Rim G c K (front a p) y b) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u)
    (sx : x∈safe G p (c-1)) (xa : G.Adj x a) (xb : ¬near G x b)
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
    obtain ⟨ws,hw,xw⟩ := carry pc np rm h g hy cu sx xa xb e no off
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
    have xt := (carry pc np rm h hw ws cu sx xa xb (.inr wt.symm) tu rest).2.2
    exact tu (fill pc np left st xt)
  have wu0 : G.Adj w (q 0) := h0.symm ▸ wu
  have wy := e.resolve_left (fun eq => sy 0 (by omega) (.inr (eq ▸ wu0)))
  exact ⟨w,wu0,LongHoleCross.through pc hh f.path sy ⟨wu0,sw⟩ wy zy f.last f.miss,sw,lw⟩

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHolePair LongHoleRoom LongHoleCircuit LongHoleFork LongHoleRigid
set_option maxHeartbeats 1500000

theorem roll_or_blank {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H : Set V} {x z w : V}
    (pc : 3≤c) (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p x z) (wu : G.Adj w (p 0)) (wz : G.Adj w z)
    (sw : ∀ i, 1 ≤ i → i≤c → ¬near G w (p i)) (l : bad G p w c 0) :
    (∃ t, G.Adj t (p 0) ∧ G.Adj t (p 1) ∧ ¬near G t x ∧ ¬near G t z ∧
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
  have done (t1 : G.Adj t (p 1)) :
      ∃ t, G.Adj t (p 0) ∧ G.Adj t (p 1) ∧ ¬near G t x ∧ ¬near G t z ∧
        ∀ i, 2 ≤ i → i≤c → ¬near G t (p i) := by
    have t0 := LongHolePlain.fill pc np edge.reverse
      (fun i hi => st (c-i) (by omega)) t1.symm
    refine ⟨t,t0,t1,st 0 (by omega),st 1 (by omega),?_⟩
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
    refine ⟨r,LongHolePlain.fill pc np edge.reverse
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

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem exclude (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (rm : Room G p S (c-1)) (h : Rim G c H (front a p) u b)
    (g : Rim G c K (front a p) y b) (hu : u∈S) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u) (cy : LongHoleUp.covers G c p S y)
    (sx : x∈safe G p (c-1)) (xa : G.Adj x a) (xb : ¬near G x b)
    {D : Set V} (f : Rim G c D q x z)
    (step : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (h0 : q 0=u)
    (sy : y∈safe G q c) (zy : G.Adj z y) (ly : bad G q y c 1) : False := by
  obtain ⟨w,wu,wz,sw,lw⟩ := strong pc hh un np rm h g hy cu sx xa xb f step h0 sy zy ly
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
      exact nf ⟨d,x,u,y,t,⟨left.path,left.first,left.last,left.miss,left.link,fun _ => Iff.rfl⟩,
        ⟨left.path,gy,td,prior,hit.symm,fun _ => Iff.rfl⟩,
        pull pc np g sx xa xb,
        (show G.Adj t u from h0 ▸ t0).symm,fun e => tx (.inr e.symm),yu⟩
    have tu : G.Adj t u := h0 ▸ t0
    exact tx (.inr (carry pc np rm g h hu cy sx xa xb (.inr tu) ty
      (useTail t rest)).2.2.symm)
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
  obtain ⟨rs,k,_⟩ := carry pc np rm g h hu cy sx xa xb (.inr ru) ry
    (useTail r (fun i lo hi => gr.2 i (by omega) hi))
  have rest (i) (lo : 2 ≤ i) (hi : i≤c) : ¬near G t (q i) := by
    have l := st (c-i+1+1) (by omega)
    change ¬near G t (q (c-(c-i))) at l
    rwa [Nat.sub_sub_self hi] at l
  have tu : ¬G.Adj t u := fun e => t0 (.inr (h0.symm ▸ e))
  have xt := (carry pc np rm h k rs cu sx xa xb (.inr tr) tu (useTail t rest)).2.2
  exact st 0 (by omega) (.inr xt.symm)

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

def options (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (x : V) : Set V :=
  {v | G.Adj v (p 1) ∧ ¬near G x v ∧ ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i)}


end LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid LongHolePlain
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_replacement_persists {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H K S : Set V} {a b x y u v : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬LongHolePlain.prism G c)
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1)) (hu : u∈S) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u) (cy : LongHoleUp.covers G c p S y)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) u b) (g : LongHoleCircuit.Rim G c K (LongHolePair.front a p) y b)
    (sx : x∈LongHoleRoom.safe G p (c-1)) (xa : G.Adj x a) (xb : ¬LongHoleTrace.near G x b) (xu : G.Adj x u)
    (l : LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c)
    (w : G.Adj v (p 1) ∧ ¬LongHoleTrace.near G x v ∧ ∀ i, 2 ≤ i → i ≤ c-1 → ¬LongHoleTrace.near G v (p i)) (uv : G.Adj u v) : G.Adj y v := by
  by_contra no
  obtain ⟨v1,xv,tail⟩ := w
  let q := front u (front v (fun i => p (i+1)))
  have hq : Path G q c := by
    refine ⟨frontLine uv (frontLine v1 (fun i => rm.path.walk (i+1))),?_,?_⟩
    · rintro (_|(_|i)) hi
      · exact uv
      · exact v1
      exact rm.path.edge (i+1) (by omega)
    rintro (_|(_|i)) (_|(_|j)) lo hi <;> try omega
    · exact rm.outside hu (j+1) (by omega)
    · exact tail (j+1) (by omega) (by omega)
    exact rm.path.far (i+1) (j+1) (by omega) (by omega)
  have yv : ¬near G y v :=
    fun t => no (t.resolve_left (fun e => rm.outside hy 1 (by omega) (.inr (e.symm ▸ v1))))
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
    exact rm.outside hy (i+1) (by omega)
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
    refine ⟨xu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xv
    exact sx (i+1) (by omega)
  have step (i) (lo : 1 ≤ i) (_hi : i<c) : q (i+1)=p i := by
    cases i with
    | zero => omega
    | succ i => rfl
  have xy := pull pc np g sx xa xb
  obtain ⟨z,hz⟩ := LongHolePin.apex pc hh bs rm hu hy cu q hq step rfl sy ly gx xy
  have zy := (fill pc np hz sy xy).symm
  exact exclude pc hh un np nf rm h g hu hy cu cy sx xa xb hz step rfl sy zy ly

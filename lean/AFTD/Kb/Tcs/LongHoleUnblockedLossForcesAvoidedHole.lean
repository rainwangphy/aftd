import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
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
# long_hole_unblocked_loss_forces_avoided_hole

Topic: graphs   Node: 5728cc5fada0

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite connected graph with c at least three, no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path, let D be a full losing region. Thus D is sealed outside the closed neighborhood of a path on at most c sites and contains a loss against the full line with spare cops at its last site. Some connected minimum full region S inside D contains a minimum region U as in LongHoleShadow.Deep. Here U is a proper connected component inside S off a path q on c+1 sites, with a gapped loss, missing both gates of a pair that closes q into an induced cycle of length c+3. Minimum for U is by cardinality over all such choices inside S.
-/

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHolePlain
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V} {S : Set V} {r u y k : V}
set_option maxHeartbeats 1500000

theorem growCore (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p S (c-1)) (cy : LongHoleUp.covers G c p S y)
    (wu : LongHoleUp.core G c p S r u) (wy : LongHoleUp.core G c p S r y)
    (ku : G.Adj k u) (ky : ¬G.Adj k y)
    (rest : ∀ i, 1 ≤ i → i≤c-1 → ¬near G k (p i)) : LongHoleUp.core G c p S r k := by
  have sk : k∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have gk : gate G p (c-1) k :=
        ⟨e.resolve_left (fun eq => rm.outside wu.1 0 hi (.inr (eq ▸ ku.symm))),rest⟩
      exact ky (cy k gk ⟨u,wu.1,ku⟩)
    exact rest i (by omega) hi e
  refine ⟨rm.closed _ wu.1 _ sk ku.symm,?_⟩
  intro H a b h
  have hu := LongHoleUp.center h (rm.outside wu.1) (wu.2 h).1 (wu.2 h).2
  have hy := LongHoleUp.center h (rm.outside wy.1) (wy.2 h).1 (wy.2 h).2
  have ka : G.Adj k a := by
    by_contra no
    have s : k∈safe G (front a p) c := by
      rintro (_|i) hi
      · exact fun e => no (e.resolve_left (fun eq => sk 0 (by omega)
          (.inr (eq.symm ▸ h.path.edge 0 (by omega)))))
      exact sk i (by omega)
    have kb := LongHolePlain.fill pc np hu s ku.symm
    exact ky (LongHolePlain.fill pc np hy.reverse (fun i _ => s (c-i) (by omega)) kb.symm)
  refine ⟨ka,?_⟩
  by_contra no
  exact ky (LongHolePlain.pull pc np hy sk ka (fun e => no (e.resolve_left (fun eq =>
    ky (eq.symm ▸ hy.link.symm)))))

end LongHoleShadow

namespace LongHoleShadow
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2100000

theorem gain {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H S : Set V} {u y a b x : V}
    (pc : 3≤c) (_hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ∀ U q d e, ¬Deep G c S U q d e)
    (hu : u∈S) (hx : x∈S)
    (h : Rim G c H (front a p) u b) (rm : Room G p S (c-1)) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u) (ya : G.Adj y a) (yb : G.Adj y b)
    (sx : x∈safe G p (c-1)) (xu : G.Adj x u) (xb : ¬near G x b)
    (l : bad G (front u (fun i => p (i+1))) y c c) :
    ∃ v, G.Adj y v ∧ ¬near G v u ∧ G.Adj v (p 1) ∧ ¬near G v b ∧ ¬near G x v ∧
      ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i) := by
  let t := front b (LongHoleRoom.back (front a p) c)
  let q := front u t
  have hq := (h.reverse.shift pc).shift pc
  have site (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : q (c-i+1) = p i := by
    rw [show c-i+1 = (c-i-1)+1+1 by omega]
    change front a p (c-(c-i-1)) = p i
    rw [show c-(c-i-1)=i+1 by omega]; rfl
  have endq : q c = p 1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using site 1 (by omega) (by omega)
  have endt : t c=p 0 := by
    have step (i : ℕ) : t (i+1)=front a p (c-i) := rfl
    have w := step (c-1)
    rw [show c-1+1=c by omega,show c-(c-1)=1 by omega] at w
    exact w
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have initial : bad G q y c 1 := by
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      simp only [pos, if_pos i.isLt]
      by_cases z : i.val=0
      · simp [f,z,q,front]
      have fi : (f i).val = c-i.val := if_neg z
      rw [fi,if_neg (by omega),site i.val (by omega) (by omega)]
      rw [show i.val=i.val-1+1 by omega]; rfl
    intro win
    have w := Op606Triangle.reindex σ win
    rw [eq] at w
    exact l w
  obtain ⟨v,e,k,off⟩ := align hq.path.walk (le_refl c) initial
  have miss (i : ℕ) (hi : i<c) : ¬near G v (q i) := off i hi.le hi.ne
  have vu : ¬near G v u := miss 0 (by omega)
  have vb : ¬near G v b := miss 1 (by omega)
  have yv : G.Adj y v := (e.resolve_left (fun eq => vb (.inr (eq.symm ▸ yb)))).symm
  have tail (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
    rw [← site i (by omega) hi]
    exact miss (c-i+1) (by omega)
  have v1 : G.Adj v (p 1) := by
    by_contra no
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
      by_cases z : i=1
      · subst i
        exact fun w => no (w.resolve_left (fun eq =>
          rm.outside hy 1 (by omega) (.inr (eq ▸ yv))))
      exact tail i (by omega) hi
    have zero : ¬near G v (p 0) := by
      intro hit
      have g : gate G p (c-1) v :=
        ⟨hit.resolve_left (fun eq => rm.outside hy 0 (by omega) (.inr (eq ▸ yv))),rest⟩
      exact vu (.inr (cu v g ⟨y,hy,yv.symm⟩))
    have sv : v∈safe G t c := by
      rintro (_|i) hi
      · exact vb
      change ¬near G v (front a p (c-i))
      rw [show c-i=c-1-i+1 by omega]
      change ¬near G v (p (c-1-i))
      by_cases z : c-1-i=0
      · rwa [z]
      exact rest _ (by omega) (by omega)
    have hy' := LongHoleUp.center h (rm.outside hy) ya yb
    have va := LongHolePlain.fill pc np (hy'.reverse.shift pc) sv yv
    exact vu (.inr (LongHolePlain.fill pc np (h.reverse.shift pc).reverse
      (fun i _ => sv (c-i) (by omega)) va.symm))
  refine ⟨v,yv,vu,v1,vb,?_,tail⟩
  intro hit
  have xv := hit.resolve_left (fun eq => vu (.inr (eq ▸ xu)))
  have gx : gate G q c x := by
    refine ⟨xu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xb
    change ¬near G x (front a p (c-i))
    rw [show c-i=c-i-1+1 by omega]
    exact sx (c-i-1) (by omega)
  have vc : G.Adj v (q c) := by rw [endq]; exact v1
  have alt : Rim G c (sites q x v c) q x v :=
    ⟨hq.path,gx,vc,miss,xv,fun _ => Iff.rfl⟩
  have sv : v∈safe G q (c-1) := fun i hi => miss i (by omega)
  obtain ⟨z,j,ez,sz,jc,lz⟩ := LongHoleBeyond.gap pc (fun w => un w.1) alt.path sv k
  have zv : G.Adj z v := ez.resolve_left (fun eq => sz c le_rfl (.inr (eq.symm ▸ vc)))
  have zx := LongHolePlain.fill pc np alt.reverse (fun i _ => sz (c-i) (by omega)) zv.symm
  have keep : HolePacking.sealed G (safe G q c) S := by
    intro r hr w hw rw'
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G w (p i) := by
      rw [← site i lo hi]
      exact hw (c-i+1) (by omega)
    apply rm.closed _ hr _ _ rw'
    intro i hi
    by_cases e : i=0
    · subst i
      intro hit
      have edge := hit.resolve_left (fun eq =>
        rm.outside hr 0 (by omega) (.inr (eq ▸ rw')))
      have wu := cu w ⟨edge,rest⟩ ⟨r,hr,rw'.symm⟩
      exact hw 0 (by omega) (.inr wu)
    exact rest i (by omega) hi
  have zs := keep _ hx _ sz zx.symm
  obtain ⟨U,zu,sub,cl,conn⟩ := HolePacking.region sz G
  have us : U ⊆ S := LongHoleSquare.sealSubset keep sub conn zu zs
  have proper : U ≠ S := fun eq => sub (show u∈U from eq.symm ▸ hu) 0 (by omega) (.inl rfl)
  have right : Rim G c H q a (p 0) := by
    change Rim G c H q (front a p (c-c)) (t c) at hq
    rw [Nat.sub_self,endt] at hq
    exact hq
  apply nf U q a (p 0)
  refine ⟨us,proper,⟨right.path,sub,cl⟩,conn,⟨z,zu,j,jc,lz⟩,
    ⟨right.path,right.first,right.last,right.miss,right.link,fun _ => Iff.rfl⟩,?_⟩
  intro w hw
  have zero := rm.outside (us hw) 0 (by omega)
  refine ⟨?_,zero⟩
  rintro (eq|wa)
  · exact zero (.inr (eq.symm ▸ h.path.edge 0 (by omega)))
  exact zero (.inr (LongHolePlain.fill pc np right (sub hw) wa.symm))

end LongHoleShadow

namespace LongHoleShadow
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem exclude (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (extra : ∀ k, G.Adj k u → ¬G.Adj k y →
      (∀ i, 1 ≤ i → i≤c-1 → ¬near G k (p i)) → LongHoleUp.covers G c p S k)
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
      obtain ⟨_,hk,_⟩ := carry pc np rm g h hu cy sx xa xb (.inr ku) ky tail
      have ck := extra k ku ky tail
      have tu : G.Adj t u := h0 ▸ t0
      exact tx (.inr (carry pc np rm hk h hu ck sx xa xb (.inr tu) tk
        (useTail t rest)).2.2.symm)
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

end LongHoleShadow

namespace LongHoleShadow
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem persist (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (extra : ∀ k, G.Adj k u → ¬G.Adj k y →
      (∀ i, 1 ≤ i → i≤c-1 → ¬near G k (p i)) → LongHoleUp.covers G c p S k)
    (bs : base G c S) (rm : Room G p S (c-1)) (hu : u∈S) (hy : y∈S)
    (cu : LongHoleUp.covers G c p S u) (cy : LongHoleUp.covers G c p S y)
    (h : Rim G c H (front a p) u b) (g : Rim G c K (front a p) y b)
    (sx : x∈safe G p (c-1)) (xa : G.Adj x a) (xb : ¬near G x b) (xu : G.Adj x u)
    (l : bad G (front u (fun i => p (i+1))) y c c)
    (w : v∈options G c p x) (uv : G.Adj u v) : G.Adj y v := by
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
  exact LongHoleShadow.exclude pc hh un np extra rm h g hu hy cu cy sx xa xb hz step rfl sy zy ly

end LongHoleShadow

namespace LongHoleShadow
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2000000

theorem seek {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H S : Set V} {u y a b : V}
    (pc : 3≤c)
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ∀ U q d e, ¬Deep G c S U q d e)
    (h : Rim G c H (front a p) u b) (rm : Room G p S (c-1))
    (hu : u∈S) (hy : y∈S) (cu : LongHoleUp.covers G c p S u)
    (l : bad G (front u (fun i => p (i+1))) y c c) : G.Adj y b := by
  have sy := rm.outside hy
  let d := front b (LongHoleRoom.back (front a p) c)
  let q := front u d
  have left : Rim G c H d u a := by
    have k := h.reverse.shift pc
    change Rim G c H d u (front a p (c-c)) at k
    rw [Nat.sub_self] at k
    exact k
  have di (i : ℕ) (lo : 0 < i) (hi : i ≤ c) : d i = p (c-i) := by
    cases i with
    | zero => omega
    | succ j =>
      change front a p (c-j) = p (c-(j+1))
      rw [show c-j=c-(j+1)+1 by omega]
      rfl
  have last : d c = p 0 := by rw [di c (by omega) le_rfl, Nat.sub_self]
  have right : Rim G c H q a (p 0) := by
    have k := left.shift pc
    rw [last] at k
    exact k
  have lq : bad G q y c 1 := by
    let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i k eq
      have v := congrArg Fin.val eq
      dsimp only [f] at v
      apply Fin.ext
      split_ifs at v <;> omega
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    intro win
    have w := Op606Triangle.reindex σ win
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      rw [show pos c i.val=i.val from if_pos i.isLt]
      by_cases e : i.val=0
      · have v : (f i).val=0 := if_pos e
        rw [v,e]
        rfl
      have v : (f i).val=c-i.val := if_neg e
      rw [v,show pos 1 (c-i.val)=(c-i.val)+1 from if_neg (by omega)]
      change d (c-i.val) = _
      rw [di _ (by omega) (by omega),Nat.sub_sub_self i.isLt.le]
      have tail (j : ℕ) (hj : 0 < j) : front u (fun k => p (k+1)) j = p j := by
        cases j with
        | zero => omega
        | succ k => rfl
      exact (tail _ (by omega)).symm
    rw [eq] at w
    exact l w
  have yu : ¬near G y u := by
    intro hit
    apply lq
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    exact hit
  by_contra no
  have nb : ¬near G y b := by
    rintro (e|t)
    · exact yu (.inr (e.symm ▸ h.link.symm))
    exact no t
  have sq : y∈safe G q c := by
    rintro (_|i) hi
    · exact yu
    change ¬near G y (d i)
    by_cases e : i=0
    · subst i; exact nb
    rw [di i (by omega) (by omega)]
    exact sy _ (by omega)
  have hq := right.path
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region sq G
  have keep : HolePacking.sealed G (safe G q c) S := by
    intro v hv w hw vw
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G w (p i) := by
      have miss : ¬near G w (d (c-i)) := hw (c-i+1) (by omega)
      rw [di _ (by omega) (by omega), Nat.sub_sub_self (by omega : i ≤ c)] at miss
      exact miss
    apply rm.closed _ hv _ _ vw
    intro i hi
    by_cases e : i=0
    · subst i
      intro hit
      have edge := hit.resolve_left (fun eq =>
        rm.outside hv 0 (by omega) (.inr (eq ▸ vw)))
      have wu := cu w ⟨edge,rest⟩ ⟨v,hv,vw.symm⟩
      exact hw 0 (by omega) (.inr wu)
    exact rest i (by omega) hi
  have ts : T ⊆ S := LongHoleSquare.sealSubset keep sub conn yt hy
  have out : u∉T := fun ut => sub ut 0 (by omega) (.inl rfl)

  apply nf T q a (p 0)
  refine ⟨ts,fun eq => out (eq.symm ▸ hu),⟨hq,sub,cl⟩,conn,⟨y,yt,1,by omega,lq⟩,
    ⟨hq,right.first,right.last,right.miss,right.link,fun _ => Iff.rfl⟩,?_⟩
  intro v hv
  have zero := rm.outside (ts hv) 0 (by omega)
  refine ⟨?_,zero⟩
  rintro (eq|ed)
  · exact zero (.inr (eq.symm ▸ right.link))
  exact zero (.inr (fill pc np right (sub hv) ed.symm))
end LongHoleShadow

namespace LongHoleShadow
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

theorem universal (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ∀ U q d e, ¬Deep G c S U q d e)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) : LongHoleUp.covers G c p S r := by
  rintro g ga ⟨z,hz,gz⟩
  by_contra no
  obtain ⟨U,q,d,e,w,_⟩ := LongHoleShadow.get pc hh np un bs cs rm hr k ga hz gz no
  exact nf U q d e w

theorem guards (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ∀ U q d e, ¬Deep G c S U q d e)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (w : LongHoleUp.core G c p S r u) :
    LongHoleUp.covers G c p S u := by
  rintro g ga ⟨z,hz,gz⟩
  obtain ⟨x,j,e,s,jc,l⟩ := fromFull pc un rm.path ga (rm.outside hr) k
  have xs : x∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => rm.closed _ hr _ (dropSafe pc s) d.symm)
  obtain ⟨T,_,t⟩ := getBranch pc rm ga hz gz xs s jc l
  obtain ⟨b,m,d,hm,bm⟩ := LongHoleFork.opposite pc bs t
  have gr := LongHoleShadow.universal pc hh un np nf bs cs rm hr k g ga ⟨z,hz,gz⟩
  have br := LongHoleShadow.universal pc hh un np nf bs cs (reverseRoom rm) hr
    (LongHoleSquare.turn k) b (d.gateBack pc) ⟨m,t.sub hm,bm⟩
  have gateR : gate G (front g p) c r := by
    refine ⟨gr.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rm.outside hr i (by omega)
  have h : Rim G c (sites (front g p) r b c) (front g p) r b :=
    ⟨t.room.path,gateR,d.1,d.2,br.symm,fun _ => Iff.rfl⟩
  exact (w.2 h).1.symm

theorem impossible (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3)) (nf : ∀ U q d e, ¬Deep G c S U q d e)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (h : Rim G c H (front a p) r b)
    (hx : x∈S) (xr : G.Adj r x) {j : ℕ} (l' : bad G
      (front b (LongHoleRoom.back p (c-1))) x c j) (gb : gate G (LongHoleRoom.back p (c-1)) (c-1) b)
    (xb : ¬near G x b) : False := by
  classical
  have pj : 0<j := by
    by_contra! m
    have zero : j=0 := by omega
    subst j
    have eq : LongHoleRoom.roster c 0 (front b (LongHoleRoom.back p (c-1))) =
        LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    unfold bad at l'
    rw [eq] at l'
    exact xb (.inr (LongHoleShadow.universal pc hh un np nf bs cs (reverseRoom rm) hx l'
      b gb ⟨r,hr,h.link.symm⟩).symm)
  have l : bad G (front b (LongHoleRoom.back (front a p) c)) x c j := by
    have eq : LongHoleRoom.roster c j (front b (LongHoleRoom.back (front a p) c)) =
        LongHoleRoom.roster c j (front b (LongHoleRoom.back p (c-1))) := by
      funext i
      unfold LongHoleRoom.roster
      have hi : pos j i.val ≤ c := by unfold pos; split <;> omega
      generalize pos j i.val = t at hi ⊢
      cases t with
      | zero => rfl
      | succ i =>
        change front a p (c-i) = p (c-1-i)
        rw [show c-i=c-1-i+1 by omega]
        rfl
    rwa [bad,eq]
  have sx := rm.outside hx
  have xa : G.Adj x a := by
    have t := fill pc np (h.reverse.shift pc) (off pc sx xb) xr
    change G.Adj x (front a p (c-c)) at t
    rwa [Nat.sub_self] at t
  let M (u : V) := {v | v∈options G c p x ∧ G.Adj u v}
  let D := Finset.univ.filter (LongHoleUp.core G c p S r)
  have ne : D.Nonempty := by
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,?_⟩⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  obtain ⟨u,mem,top⟩ := Finset.exists_max_image D (fun z => (M z).ncard) ne
  have wu : LongHoleUp.core G c p S r u := (Finset.mem_filter.mp mem).2
  have cu := LongHoleShadow.guards pc hh un np nf bs cs rm hr k wu
  have keep {K : Set V} {a' b' : V} (f : Rim G c K (front a' p) r b') :=
    LongHoleUp.center f (rm.outside wu.1) (wu.2 f).1 (wu.2 f).2
  have f := keep h
  have xu := pull pc np f sx xa xb
  obtain ⟨y,yx,yu,miss,ly⟩ := drive pc f j pj l xu
  have sy : y∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have gy : gate G p (c-1) y :=
        ⟨e.resolve_left (fun eq => sx 0 (by omega) (.inr (eq ▸ yx.symm))),miss⟩
      exact yu (.inr (cu y gy ⟨x,hx,yx⟩))
    exact miss _ (by omega) hi e
  have wy : LongHoleUp.core G c p S r y := by
    refine ⟨rm.closed _ hx _ sy yx.symm,?_⟩
    intro K a' b' h'
    have hy := rm.closed _ hx _ sy yx.symm
    have yb := LongHoleShadow.seek pc np nf (keep h') rm wu.1 hy cu ly
    have ya : G.Adj y a' := by
      by_contra no
      have offy : y∈safe G (front a' p) c := by
        rintro (_|i) hi
        · exact fun e => no (e.resolve_left (fun eq => sy 0 (by omega)
            (.inr (eq.symm ▸ h'.path.edge 0 (by omega)))))
        exact sy _ (by omega)
      exact yu (.inr (fill pc np (keep h').reverse (fun i _ => offy (c-i) (by omega)) yb.symm))
    exact ⟨ya,yb⟩
  have cy := LongHoleShadow.guards pc hh un np nf bs cs rm hr k wy
  have fy := LongHoleUp.center h sy (wy.2 h).1 (wy.2 h).2
  have ext (v : V) (vu : G.Adj v u) (vy : ¬G.Adj v y)
      (rest : ∀ i, 1 ≤ i → i≤c-1 → ¬near G v (p i)) : LongHoleUp.covers G c p S v :=
    LongHoleShadow.guards pc hh un np nf bs cs rm hr k (growCore pc np rm cy wu wy vu vy rest)
  have sub : M u ⊆ M y := by
    rintro v ⟨w,e⟩
    exact ⟨w,LongHoleShadow.persist pc hh un np ext bs rm wu.1 wy.1 cu cy f fy sx xa xb xu ly w e⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wy⟩))
  obtain ⟨v,yv,vu,v1,_,xv,tail⟩ := LongHoleShadow.gain pc hh un np nf wu.1 hx f rm wy.1 cu (wy.2 h).1 (wy.2 h).2 sx xu xb ly
  have vm : v∈M y := ⟨⟨v1,xv,tail⟩,yv⟩
  rw [← eq] at vm
  exact vu (.inr vm.2.symm)



end LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 1500000

theorem long_hole_unblocked_loss_forces_avoided_hole {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (m : ℕ) (D : Set V) (e : LongHoleFork.full G c m D) :
    ∃ S U q d e, S ⊆ D ∧ LongHoleFork.base G c S ∧ (G.induce S).Connected ∧
      LongHoleShadow.Deep G c S U q d e ∧ LongHoleShadow.Min G c S U := by
  obtain ⟨S,T,W,p,a,b,r,i,y,sd,bs,cs,f⟩ := LongHoleFork.split hc pc hh un e
  by_cases ex : ∃ U q d e, LongHoleShadow.Deep G c S U q d e
  · obtain ⟨U,q,d,e,w⟩ := ex
    obtain ⟨T',p',a',b',s,sm⟩ := LongHoleShadow.pick w
    exact ⟨S,T',p',a',b',sd,bs,cs,s,sm⟩
  have nf : ∀ U q d e, ¬LongHoleShadow.Deep G c S U q d e :=
    fun U q d e v => ex ⟨U,q,d,e,v⟩
  exfalso
  have rm := f.left.parent
  have gr : gate G (front a p) c r := by
    refine ⟨f.first.symm,?_⟩
    rintro (_|m) lo hi
    · omega
    exact rm.outside f.middle m (by omega)
  have h : Rim G c (sites (front a p) r b c) (front a p) r b :=
    ⟨f.left.room.path,gr,f.rear.1,f.rear.2,f.last.symm,fun _ => Iff.rfl⟩
  obtain ⟨ry,yu,j,_,ly⟩ := f.after
  exact LongHoleShadow.impossible pc hh un np nf bs cs rm f.middle f.loss h
    (f.right.sub yu) ry ly (f.rear.gateBack pc) (f.right.room.outside yu 0 (by omega))

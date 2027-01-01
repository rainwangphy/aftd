import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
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
# long_hole_unblocked_gate_miss_preserves_parent

Topic: graphs   Node: 3cc5a40745b9

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three and suppose a finite graph has no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path. A losing robber off a full path in a connected minimum region S misses a private entrance touching S. Then there is a path q on sites zero to c with two closure pairs d,e and y,z forming a prism. There is a proper connected region T inside S, clear of the first hole, with a losing robber x adjacent to y,z at an interior gap. Both alignments lose at the corresponding gates and both shifts are blocked at x. The full loser y also belongs to S. More precisely T lies in a region R inside S avoiding q(1) through q(c) and all their neighbors. Every exit from R still clear of those sites sees both q(0) and e and has exactly the same neighbors in R as q(0). The size of T is minimum among such regions carrying a gapped loss with this condition on R.
-/

namespace LongHoleParent
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHoleShadow
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V}
    {S T : Set V} {a b u r : V}
set_option maxHeartbeats 1800000

def tail (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Set V :=
  {z | ∀ i, 1 ≤ i → i ≤ c → ¬near G z (p i)}

def parent (G : SimpleGraph V) (c : ℕ) (S T : Set V) (p : ℕ → V) (b : V) : Prop :=
  ∃ R : Set V, T ⊆ R ∧ R ⊆ S ∧ R ⊆ tail G c p ∧
    ∀ y ∈ R, ∀ z ∉ R, z ∈ tail G c p → G.Adj y z →
      G.Adj z b ∧ G.Adj z (p 0) ∧ ∀ r ∈ R, (G.Adj z r ↔ G.Adj (p 0) r)

def least (G : SimpleGraph V) (c : ℕ) (S T : Set V) : Prop :=
  ∀ U q d e, Deep G c S U q d e → parent G c S U q e → T.ncard ≤ U.ncard

theorem pick (h : Deep G c S T p a b) (ht : parent G c S T p b) :
    ∃ U q d e, Deep G c S U q d e ∧ parent G c S U q e ∧ least G c S U := by
  classical
  let P (n : ℕ) := ∃ U q d e, Deep G c S U q d e ∧ parent G c S U q e ∧ U.ncard=n
  have ex : ∃ n, P n := ⟨_,T,p,a,b,h,ht,rfl⟩
  obtain ⟨U,q,d,e,w,pr,eq⟩ := Nat.find_spec ex
  exact ⟨U,q,d,e,w,pr,fun W s f g he pa =>
    eq.le.trans (Nat.find_min' ex ⟨W,s,f,g,he,pa,rfl⟩)⟩

theorem advance [Fintype V] (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (w : Deep G c S T p a b)
    (gu : gate G p c u) (hr : r∈T) (ur : G.Adj u r) {U : Set V} (ut : U ⊆ T) :
    parent G c S U (front u p) (p c) := by
  refine ⟨T,ut,w.sub,?_,?_⟩
  · rintro x hx (_|i) lo hi
    · omega
    exact w.room.outside hx i (by omega)
  intro y hy z out zs yz
  have off (i : ℕ) (l : i<c) : ¬near G z (p i) := zs (i+1) (by omega) (by omega)
  have zc : G.Adj z (p c) := by
    by_contra no
    apply out
    apply w.room.closed y hy z _ yz
    intro i hi e
    rcases hi.lt_or_eq with h|rfl
    · exact off i h e
    exact no (e.resolve_left fun eq => w.room.outside hy i le_rfl (.inr (eq ▸ yz)))
  have uz := LongHoleRoom.cross pc hh w.room.path gu hr ur w.room.outside w.conn hy yz zc off
  have rim : Rim G c (sites p u z c) p u z :=
    ⟨w.room.path,gu,zc,off,uz,fun _ => Iff.rfl⟩
  refine ⟨zc,uz.symm,?_⟩
  intro t ht
  exact ⟨fun e => (LongHolePlain.fill pc np rim.reverse (w.reverse.room.outside ht) e).symm,
    fun e => (LongHolePlain.fill pc np rim (w.room.outside ht) e).symm⟩

theorem frontInside (pr : parent G c S T p b) (hr : r∈T)
    (gu : gate G p c u) (ur : G.Adj u r) (off : ¬near G r (p 0)) : u∈S := by
  obtain ⟨R,sub,small,_,rule⟩ := pr
  apply small
  by_contra out
  have hit := (rule r (sub hr) u out gu.2 ur.symm).2.2 r (sub hr)
  exact off (.inr (hit.mp ur).symm)

variable [Fintype V] [DecidableRel G.Adj]

theorem get (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (l : bad G p r c c) (ga : gate G p (c-1) a)
    (hu : u∈S) (au : G.Adj a u) (no : ¬G.Adj a r) :
    ∃ U q d e, Deep G c S U q d e ∧ parent G c S U q e ∧ least G c S U := by
  obtain ⟨p',T,d,b,w,t,rt,k,bq,wt,bw,br⟩ :=
    LongHolePlain.choose pc hh bs rm hr l ga hu au no
  obtain ⟨v,h⟩ := LongHolePlain.oldRim pc hh cs t bq wt bw
  have rr := reverseRoom t.parent
  have gb := bq.gateBack pc
  obtain ⟨z,j,zr,sz,jc,lz⟩ := fromFull pc un rr.path gb (rr.outside hr)
    (LongHoleSquare.turn k)
  have rz := (zr.resolve_left (fun eq => sz 0 (by omega) (.inr (eq.symm ▸ br.symm)))).symm
  have zs := rr.closed _ hr _ (dropSafe pc sz) rz
  obtain ⟨U,hz,g⟩ := getBranch pc rr gb hr br zs sz jc lz
  have gr : gate G (front b (LongHoleRoom.back p' (c-1))) c r := by
    refine ⟨br.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rr.outside hr i (by omega)
  refine LongHoleParent.pick (T := U) (a := v) (b := d)
    (p := front b (LongHoleRoom.back p' (c-1))) ?_ ?_
  swap
  · refine ⟨S,g.sub,Set.Subset.rfl,?_,?_⟩
    · rintro x hx (_|i) lo hi
      · omega
      exact rr.outside hx i (by omega)
    intro x hx y out ys xy
    exact (out (rr.closed x hx y (fun i hi => ys (i+1) (by omega) (by omega)) xy)).elim
  refine ⟨g.sub,g.proper,g.room,g.conn,g.loss,h,?_⟩
  intro x hx
  have xd : ¬near G x d := by
    rintro (eq|ed)
    · exact g.room.outside hx c le_rfl (.inr (eq.symm ▸ h.last))
    exact t.room.outside rt 0 (by omega) (.inr
      (LongHoleRoom.cross pc hh h.path gr hz rz g.room.outside g.conn hx ed h.last h.miss))
  refine ⟨?_,xd⟩
  rintro (eq|ed)
  · exact xd (.inr (eq.symm ▸ h.link))
  exact xd (.inr (LongHolePlain.fill pc np h (g.room.outside hx) ed.symm))

end LongHoleParent

namespace LongHoleParent
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHoleShadow
set_option maxHeartbeats 2100000

theorem deny {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S T : Set V} {a b u r x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (bs : base G c S)
    (w : Deep G c S T p a b) (sm : least G c S T)
    (gu : gate G p c u) (hu : r∈T) (ur : G.Adj u r) (hx : x∈T) :
    ∀ j ≤ c, ∀ y, near G y x → y ∈ safe G (front u p) c → ¬bad G (front u p) y c j := by
  intro j jc y yx sy ly
  obtain ⟨e,t,ht,et,ec,off⟩ := LongHoleShadow.rear pc bs w
  have ue := LongHoleRoom.cross pc hh w.room.path gu hu ur w.room.outside w.conn
    ht et.symm ec off
  have h : Rim G c (sites p u e c) p u e :=
    ⟨w.room.path,gu,ec,off,ue,fun _ => Iff.rfl⟩
  have keep := LongHoleCircuit.confine pc hh h w.room w.conn hu ur
  have yt := yx.elim (fun eq => show y∈T from eq.symm ▸ hx)
    (fun e => keep _ hx _ sy e.symm)
  obtain ⟨U,yu,sub,cl,conn⟩ := HolePacking.region sy G
  have ut : U ⊆ T := LongHoleSquare.sealSubset keep sub conn yu yt
  have shift := h.shift pc
  have rim : Rim G c (sites (front u p) e (p c) c) (front u p) e (p c) :=
    ⟨shift.path,shift.first,shift.last,shift.miss,shift.link,fun _ => Iff.rfl⟩
  have away (z : V) (hz : z∈U) : ¬near G z e ∧ ¬near G z (p c) := by
    have miss := w.room.outside (ut hz) c le_rfl
    refine ⟨?_,miss⟩
    intro hit
    have ze := hit.resolve_left (fun eq => miss (.inr (eq.symm ▸ ec)))
    exact miss (.inr (LongHolePlain.fill pc np rim (sub hz) ze.symm))
  have small : Deep G c S U (front u p) e (p c) :=
    ⟨ut.trans w.sub,fun eq => w.proper (Set.Subset.antisymm w.sub (eq ▸ ut)),
      ⟨shift.path,sub,cl⟩,conn,⟨y,yu,j,jc,ly⟩,rim,away⟩
  have eq := Set.eq_of_subset_of_ncard_le ut (sm U _ _ _ small (advance pc hh np w gu hu ur ut))
  exact sub (show r∈U from eq.symm ▸ hu) 0 (by omega) (.inr ur.symm)

theorem stop {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S T : Set V} {a b u r x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (bs : base G c S)
    (w : Deep G c S T p a b) (sm : least G c S T)
    (gu : gate G p c u) (hu : r∈T) (ur : G.Adj u r) (hx : x∈T) :
    block G p c u x := by
  intro j jc y yx
  exact LongHoleParent.deny pc hh np bs w sm gu hu ur hx j jc y (.inr yx)

theorem exitAt {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c j : ℕ} {p : ℕ → V} {S T : Set V} {a b u r x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c) (bs : base G c S)
    (w : Deep G c S T p a b) (sm : least G c S T)
    (gu : gate G p c u) (hu : r∈T) (ur : G.Adj u r) (hx : x∈T) (l : bad G p x c j) :
    j ≠ c ∧ ∃ v, G.Adj v x ∧ G.Adj v (p c) ∧
      (∀ i, i<c → ¬near G v (p i)) ∧ bad G p v c c := by
  have fullOut (z : V) (hz : z∈T) (lz : bad G p z c c) : False := by
    have short : Path G p (c-1) := ⟨w.room.path.walk,
      fun i hi => w.room.path.edge i (by omega),
      fun i k ik hk => w.room.path.far i k ik (by omega)⟩
    have gateU : gate G p (c-1) u := ⟨gu.1,fun i lo hi => gu.2 i lo (by omega)⟩
    have sz : z∈safe G p (c-1) := fun i hi => w.room.outside hz i (by omega)
    obtain ⟨y,k,yz,sy,kc,ly⟩ := fromFull pc un short gateU sz lz
    exact LongHoleParent.deny pc hh np bs w sm gu hu ur hz k kc y yz sy ly
  refine ⟨fun eq => fullOut x hx (eq ▸ l),?_⟩
  obtain ⟨y,e,t,free⟩ := align w.room.path.walk (le_refl c) l
  have short (i) (hi : i<c) : ¬near G y (p i) := free i hi.le (by omega)
  have out : y∉T := fun hy => fullOut y hy t
  have yx := e.resolve_left (fun eq => out (eq.symm ▸ hx))
  refine ⟨y,yx,?_,short,t⟩
  by_contra miss
  apply out
  apply w.room.closed _ hx _ _ yx.symm
  intro i hi hit
  by_cases eq : i=c
  · subst i
    exact miss (hit.resolve_left (fun d => w.room.outside hx c le_rfl (.inr (d ▸ yx.symm))))
  exact short _ (by omega) hit

end LongHoleParent

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHoleShadow LongHoleParent
set_option maxHeartbeats 2400000

theorem long_hole_unblocked_gate_miss_preserves_parent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r u : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (hu : u∈S) (au : G.Adj a u) (no : ¬G.Adj a r) :
    ∃ (T : Set V) (q : ℕ → V) (d e y z x : V) (j : ℕ),
      Deep G c S T q d e ∧ parent G c S T q e ∧ least G c S T ∧
      y∈S ∧ x∈T ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q y z c) q y z ∧
      G.Adj d y ∧ G.Adj e z ∧ ¬G.Adj d z ∧ ¬G.Adj y e ∧
      x∈S ∧ c+2 ≤ G.degree x ∧ x∈LongHoleRoom.safe G q c ∧
      ¬LongHoleTrace.near G x d ∧ ¬LongHoleTrace.near G x e ∧ G.Adj y x ∧ G.Adj z x ∧
      0<j ∧ j<c ∧ LongHoleRoom.bad G q x c j ∧
      LongHoleRoom.bad G q z c c ∧ LongHoleRoom.bad G (LongHoleRoom.back q c) y c c ∧
      LongHoleRoom.block G q c y x ∧ LongHoleRoom.block G (LongHoleRoom.back q c) c z x := by
  obtain ⟨T,q,d,e,w,pr,sm⟩ := LongHoleParent.get pc hh np un bs cs rm hr l ga hu au no
  obtain ⟨x,hx,j,jc,k⟩ := w.loss
  obtain ⟨t,f,hf,tf,tc,off⟩ := LongHoleShadow.rear pc bs w
  obtain ⟨nj,y,yx,ye,yf,ly⟩ := LongHoleParent.exitAt pc hh np un bs w.reverse sm
    (endGate tc off) hf tf hx (reverseBad k jc)
  have gy : gate G q c y := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using ye,?_⟩
    intro i lo hi
    have h := yf (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  obtain ⟨lt,z,zx,ze,zf,lz⟩ := LongHoleParent.exitAt pc hh np un bs w sm gy hx yx hx k
  have gz := endGate ze zf
  have yz := LongHoleRoom.cross pc hh w.room.path gy hx yx w.room.outside w.conn hx zx.symm ze zf
  have bl := LongHoleParent.stop pc hh np bs w sm gy hx yx hx
  have rr := LongHoleParent.stop pc hh np bs w.reverse sm gz hx zx hx
  have large := twoHigh pc w.room gy yx gz zx hx yz k (by omega) bl rr (by omega)
  have h := w.rim
  obtain ⟨xd,xe⟩ := w.away x hx
  have sx := w.room.outside hx
  have miss : ¬G.Adj y e := by
    intro ed
    have alt : Rim G c (sites q y e c) q y e :=
      ⟨h.path,gy,h.last,h.miss,ed,fun _ => Iff.rfl⟩
    exact xe (.inr (LongHolePlain.fill pc np alt sx yx))
  have miss' : ¬G.Adj d z := by
    intro ed
    have alt : Rim G c (sites q d z c) q d z :=
      ⟨h.path,h.first,ze,zf,ed,fun _ => Iff.rfl⟩
    exact xd (.inr (LongHolePlain.fill pc np alt.reverse (w.reverse.room.outside hx) zx))
  have dy := LongHolePlain.headLink pc np h gy miss
  have ez := LongHolePlain.headLink pc np h.reverse gz (fun ed => miss' ed.symm)
  have hy := frontInside pr hx gy yx (sx 0 (by omega))
  exact ⟨T,q,d,e,y,z,x,j,w,pr,sm,hy,hx,⟨h.path,gy,ze,zf,yz,fun _ => Iff.rfl⟩,dy,ez,miss',miss,
    w.sub hx,large.1,sx,xd,xe,yx,zx,by omega,by omega,k,lz,ly,bl,rr⟩

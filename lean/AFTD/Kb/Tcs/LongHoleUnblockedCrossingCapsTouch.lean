import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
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
# long_hole_unblocked_crossing_caps_touch

Topic: graphs   Node: 3827f4949cae

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Suppose c cops lose in a finite connected graph, c is at least three, no hole is longer than c+3, there is no blocked full path and every charged vertex has at least two neighbors on every hole of length c+3. Label consecutive sites of one such hole 0 through 5. Let x and y see just the pairs 0,1 and 4,5 respectively on the hole. Replace sites 2 and 3 together by u and v, preserving the rest of the hole in order. If x sees v and y sees u, then x and y must be adjacent.
-/

namespace LongHoleCross
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x y r u v z : V}
    {H K : Set V}
set_option maxHeartbeats 1400000

structure Tip (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (a b x : V) : Prop where
  first : G.Adj x (p 0)
  second : G.Adj x (p 1)
  tail : ∀ i, 2 ≤ i → i≤c → ¬near G x (p i)
  left : ¬near G x a
  right : ¬near G x b

theorem Tip.rev (ht : Tip G (LongHoleRoom.back p c) c b a y) :
    ∀ i, i+2≤c → ¬near G y (p i) := by
  intro i hi
  have w := ht.tail (c-i) (by omega) (by omega)
  rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at w

variable [Fintype V] [DecidableRel G.Adj]
theorem outside (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (h : Path G p c) :
    ∃ w, charged G c w ∧ w∈safe G p c := by
  have k := sweep hc pc hh un hl h (fun i hi => by omega)
  unfold markedCover at k
  push Not at k
  exact k

omit [DecidableRel G.Adj] in
theorem through (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Path G p c)
    (s : r∈safe G p c) (ga : gate G p c a) (ar : G.Adj a r)
    (br : G.Adj b r) (be : G.Adj b (p c)) (off : ∀ i, i<c → ¬near G b (p i)) :
    G.Adj a b := by
  obtain ⟨D,hr,sub,_,conn⟩ := HolePacking.region s G
  exact cross pc hh h ga hr ar sub conn hr br.symm be off

theorem exchange (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (t : dense G c)
    (h : Rim G c H p a b) (k : Rim G c K p u v) : G.Adj u b ∧ G.Adj a v := by
  obtain ⟨w,cw,sw⟩ := outside hc pc hh hl un h.path
  have l := both h (t h) cw sw
  have m := both k (t k) cw sw
  exact ⟨through pc hh h.path sw k.first m.1 l.2 h.last h.miss,
    through pc hh h.path sw h.first l.1 m.2 k.last k.miss⟩

theorem side (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (t : dense G c)
    (h : Rim G c H p a b) (k : Rim G c K p u v) (tx : Tip G p c a b x) :
    ¬near G x u ∧ ∃ z, charged G c z ∧ gate G p c z ∧ G.Adj a z ∧
      ¬near G z x ∧ ¬G.Adj z v := by
  have left := h.reverse.shift pc
  let q := front b (LongHoleRoom.back p c)
  obtain ⟨z,cz,sz⟩ := outside hc pc hh hl un left.path
  obtain ⟨az,pz⟩ := both left (t left) cz sz
  have pz' : G.Adj (p 0) z := by simpa only [LongHoleRoom.back,Nat.sub_self] using pz
  have gz : gate G p c z := by
    refine ⟨pz'.symm,?_⟩
    intro i lo hi
    have w := sz (c-i+1) (by omega)
    change ¬near G z (p (c-(c-i))) at w
    rwa [Nat.sub_sub_self hi] at w
  have xe : G.Adj x (q c) := by
    have eq : q c = p 1 := by
      change front b (LongHoleRoom.back p c) c = _
      rw [show c=c-1+1 by omega]
      change p (c-1+1-(c-1)) = _
      rw [show c-1+1-(c-1)=1 by omega]
    rw [eq]; exact tx.second
  have xf (i) (hi : i<c) : ¬near G x (q i) := by
    cases i with
    | zero => exact tx.right
    | succ i => exact tx.tail (c-i) (by omega) (by omega)
  have zx : ¬near G z x := by
    rintro (eq|e)
    · exact tx.left (.inr (eq ▸ az.symm))
    exact tx.left (.inr (through pc hh left.path sz left.first az e.symm xe xf).symm)
  obtain ⟨ub,_⟩ := exchange hc pc hh hl un t h k
  have gu : gate G q c u := by
    refine ⟨ub,?_⟩
    rintro (_|i) lo hi
    · omega
    exact k.first.2 (c-i) (by omega) (by omega)
  have xu : ¬near G x u := by
    rintro (eq|e)
    · exact tx.right (.inr (eq.symm ▸ ub))
    have q' : Rim G c (sites q u x c) q u x := ⟨left.path,gu,xe,xf,e.symm,fun _ => Iff.rfl⟩
    exact zx (.inr (both q' (t q') cz sz).2.symm)
  refine ⟨xu,z,cz,gz,az,zx,?_⟩
  intro zv
  have k' : Rim G c (sites p z v c) p z v := ⟨h.path,gz,k.last,k.miss,zv,fun _ => Iff.rfl⟩
  obtain ⟨w,cw,sw⟩ := outside hc pc hh hl un h.path
  have zw := (both k' (t k') cw sw).1
  have gw : gate G q c w := by
    refine ⟨(both h (t h) cw sw).2.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact sw (c-i) (by omega)
  have d := through pc hh left.path sz gw zw.symm pz left.last left.miss
  exact sw 0 (by omega) (.inr (by simpa only [LongHoleRoom.back,Nat.sub_self] using d))

def switch (p : ℕ → V) (c : ℕ) (x y : V) (i : ℕ) :=
  if i=0 then x else if i<c then p i else y

omit [Fintype V] [DecidableRel G.Adj] in
theorem crossPath (pc : 3≤c) (hp : Path G p c) (tx : Tip G p c a b x)
    (ty : Tip G (LongHoleRoom.back p c) c b a y) (no : ¬G.Adj x y) :
    Path G (switch p c x y) c := by
  let q := switch p c x y
  have zero : q 0=x := rfl
  have last : q c=y := by simp [q,switch,show c≠0 by omega]
  have mid (i) (lo : 0 < i) (hi : i<c) : q i=p i := by
    simp [q,switch,hi,lo.ne']
  have edge (i) (hi : i<c) : G.Adj (q i) (q (i+1)) := by
    by_cases eq : i=0
    · subst i; rw [zero,mid 1 (by decide) (by omega)]; exact tx.second
    rw [mid i (by omega) hi]
    rcases lt_or_eq_of_le (show i+1≤c by omega) with lt|endp
    · rw [mid (i+1) (by omega) lt]; exact hp.edge i hi
    rw [endp,last]
    have e := ty.second.symm
    rwa [LongHoleRoom.back,show c-1=i by omega] at e
  refine ⟨?_,edge,?_⟩
  · intro i
    by_cases lt : i<c
    · exact .inr (edge i lt)
    left
    simp [switch,lt,show i≠0 by omega,show ¬i+1<c by omega]
  intro i k ik kc
  change ¬near G (q i) (q k)
  rcases lt_or_eq_of_le kc with lt|eq
  · rw [mid k (by omega) lt]
    by_cases z : i=0
    · subst i; rw [zero]; exact tx.tail k (by omega) kc
    rw [mid i (by omega) (by omega)]
    exact hp.far i k ik kc
  rw [eq,last]
  intro e
  by_cases z : i=0
  · subst i
    rw [zero] at e
    exact no (e.resolve_left (fun d => ty.rev 0 (by omega) (.inr (d ▸ tx.first))))
  rw [mid i (by omega) (by omega)] at e
  exact ty.rev i (by omega) (flip e)

theorem join (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (t : dense G c)
    (h : Rim G c H p a b) (k : Rim G c K p u v)
    (tx : Tip G p c a b x) (ty : Tip G (LongHoleRoom.back p c) c b a y)
    (xv : G.Adj x v) (yu : G.Adj y u) : G.Adj x y := by
  by_contra no
  obtain ⟨xu,z,cz,gz,az,zx,zv⟩ := side hc pc hh hl un t h k tx
  have yv := (side hc pc hh hl un t h.reverse k.reverse ty).1
  have av := (exchange hc pc hh hl un t h k).2
  let q := switch p c x y
  have zero : q 0=x := rfl
  have last : q c=y := by simp [q,switch,show c≠0 by omega]
  have mid (i) (lo : 0 < i) (hi : i<c) : q i=p i := by
    simp [q,switch,hi,lo.ne']
  have path : Path G q c := crossPath pc h.path tx ty no
  have gv : gate G q c v := by
    refine ⟨xv.symm,?_⟩
    intro i lo hi e
    rcases lt_or_eq_of_le hi with lt|eq
    · rw [mid i lo lt] at e; exact k.miss i lt e
    rw [eq,last] at e; exact yv (flip e)
  have ue : G.Adj u (q c) := by rw [last]; exact yu.symm
  have uf (i) (hi : i<c) : ¬near G u (q i) := by
    by_cases iz : i=0
    · subst i; exact fun d => xu (flip d)
    rw [mid i (by omega) hi]
    exact k.first.2 i (by omega) hi.le
  have rim : Rim G c (sites q v u c) q v u :=
    ⟨path,gv,ue,uf,k.link.symm,fun _ => Iff.rfl⟩
  have sa : a∈safe G q c := by
    intro i hi e
    by_cases iz : i=0
    · subst i; exact tx.left (flip e)
    rcases lt_or_eq_of_le hi with lt|eq
    · rw [mid i (by omega) lt] at e
      exact h.first.2 i (by omega) hi e
    rw [eq,last] at e; exact ty.right (flip e)
  have zf (i) (hi : i<c) : ¬near G z (q i) := by
    by_cases iz : i=0
    · subst i; exact zx
    rw [mid i (by omega) hi]
    exact gz.2 i (by omega) hi.le
  have ze : G.Adj z (q c) := by
    by_contra neg
    have sz : z∈safe G q c := by
      intro i hi hit
      rcases lt_or_eq_of_le hi with lt|eq
      · exact zf i lt hit
      rw [eq] at hit
      exact neg (hit.resolve_left (fun d => sa _ le_rfl (.inr (d ▸ az))))
    exact zv (both rim (t rim) cz sz).1.symm
  exact zv (through pc hh path sa gv av.symm az.symm ze zf).symm

end LongHoleCross

theorem long_hole_unblocked_crossing_caps_touch {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c)
    (un : ¬LongHoleFork.stopped G c) (t : LongHoleRigid.dense G c)
    {H K : Set V} {p : ℕ → V} {a b u v x y : V}
    (h : LongHoleCircuit.Rim G c H p a b) (k : LongHoleCircuit.Rim G c K p u v)
    (tx : LongHoleCross.Tip G p c a b x)
    (ty : LongHoleCross.Tip G (LongHoleRoom.back p c) c b a y)
    (xv : G.Adj x v) (yu : G.Adj y u) : G.Adj x y := by
  exact LongHoleCross.join hc pc hh hl un t h k tx ty xv yu

import AFTD.Prelude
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
# long_hole_unblocked_clean_replacement_exchange

Topic: graphs   Node: ec3265eab4b9

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite graph, let c be at least three and suppose there is no hole longer than c+3, no blocked full path, and no induced cycle of length c+3 with an outside vertex seeing just one cycle site. Suppose a path p on sites 0 through c closes into such cycles both with a,b and with u,v, where a and u see the first site and b and v the last. Let x be a vertex seeing sites 0 and 2 and missing the closed neighborhoods of all other path sites and of a,b,u,v. Some neighbor r of x defeats the cops on sites 1 through c with the cops to move. Then a sees v and u sees b.
-/

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {H K S : Set V} {a b x y u v r t w z : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem forceRear (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b)
    (x0 : G.Adj x (p 0)) (x2 : G.Adj x (p 2))
    (off : ∀ i, 1 ≤ i → i≤c → i≠2 → ¬near G x (p i))
    (xa : ¬near G x a) (xb : ¬near G x b)
    (xr : G.Adj x r) (miss : ∀ i, 1 ≤ i → i≤c → ¬near G r (p i)) :
    G.Adj r b := by
  let d := front b (LongHoleRoom.back p c)
  let e := front a d
  have left : Rim G c H d a (p 0) := by
    have w := h.reverse.shift pc
    change Rim G c H d a (p (c-c)) at w
    rwa [Nat.sub_self] at w
  have last : d c=p 1 := by
    change front b (LongHoleRoom.back p c) c = _
    rw [show c=c-1+1 by omega]
    change p (c-1+1-(c-1)) = _
    rw [show c-1+1-(c-1)=1 by omega]
  have right : Rim G c H e (p 0) (p 1) := by
    have w := left.shift pc
    rwa [last] at w
  have tip : e c=p 2 := by
    change front a (front b (LongHoleRoom.back p c)) c = _
    rw [show c=c-2+1+1 by omega]
    change p (c-2+1+1-(c-2)) = _
    rw [show c-2+1+1-(c-2)=2 by omega]
  have endx : G.Adj x (e c) := by rwa [tip]
  have old (i) (hi : i<c) : ¬near G x (e i) := by
    obtain _|(_|i) := i
    · exact xa
    · exact xb
    exact off (c-i) (by omega) (by omega) (by omega)
  have hx : Rim G c (sites e (p 0) x c) e (p 0) x :=
    ⟨right.path,right.first,endx,old,x0.symm,fun _ => Iff.rfl⟩
  by_contra no
  have sd : r∈safe G d c := by
    rintro (_|i) hi
    · exact fun t => no (t.resolve_left (fun eq => miss c (by omega) le_rfl
        (.inr (eq.symm ▸ h.last))))
    exact miss (c-i) (by omega) (by omega)
  have ra : G.Adj r a := by
    by_contra ny
    have se : r∈safe G e c := by
      rintro (_|i) hi
      · exact fun t => ny (t.resolve_left (fun eq => sd 0 (by omega)
          (.inr (eq.symm ▸ h.link))))
      exact sd i (by omega)
    have r0 := fill pc np hx.reverse (fun i _ => se (c-i) (by omega)) xr
    exact ny (fill pc np left.reverse (fun i _ => sd (c-i) (by omega)) r0.symm)
  have gr : gate G e c r := by
    refine ⟨ra,?_⟩
    rintro (_|i) lo hi
    · omega
    exact sd _ (by omega)
  have k : Rim G c (sites e r x c) e r x :=
    ⟨right.path,gr,endx,old,xr.symm,fun _ => Iff.rfl⟩
  obtain ⟨v,hv,ne,hit⟩ := second pc np k (e c)
    ((k.sites _).mpr (.inr (.inr ⟨c,le_rfl,rfl⟩))) right.last
  rcases (k.sites v).mp hv with eq|eq|⟨i,hi,rfl⟩
  · subst v
    exact miss 1 le_rfl (by omega) (.inr hit.symm)
  · subst v
    exact off 1 le_rfl (by omega) (by omega) (.inr hit.symm)
  exact right.miss i (hi.lt_of_ne (fun h' => ne (congrArg e h'))) (.inr hit)

theorem crossed (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b) (k : Rim G c K p u v)
    (l : bad G p r c 0) (rb : G.Adj r b) (rv : G.Adj r v) :
    G.Adj a v := by
  have miss (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c) : ¬near G r (p i) := by
    intro hit
    apply l
    refine Op606Rotation.covered_win ⟨⟨i-1,by omega⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_neg (by omega : ¬i-1<0),
      Nat.sub_add_cancel lo] using hit
  by_cases zero : near G r (p 0)
  · have rr : G.Adj r (p 0) := zero.resolve_left (fun eq =>
      miss 1 le_rfl (by omega) (.inr (eq.symm ▸ h.path.edge 0 (by omega))))
    have gr : gate G p c r := ⟨rr,miss⟩
    have t : Rim G c (sites p r b c) p r b :=
      ⟨h.path,gr,h.last,h.miss,rb,fun _ => Iff.rfl⟩
    have f : Rim G c (sites p r v c) p r v :=
      ⟨h.path,gr,k.last,k.miss,rv,fun _ => Iff.rfl⟩
    have sr : r∈safe G (LongHoleRoom.back p c) (c-1) :=
      fun i hi => miss (c-i) (by omega) (by omega)
    have lr := reverseBad l (Nat.zero_le c)
    rw [Nat.sub_zero] at lr
    obtain ⟨w,_,wr,sw,_,_⟩ := LongHoleBeyond.gap pc (fun s => un s.1) h.reverse.path sr lr
    have rw' : G.Adj r w := (wr.resolve_left (fun eq => sw c le_rfl
      (.inr (by simpa only [LongHoleRoom.back,Nat.sub_self] using
        (show G.Adj w (p 0) from eq.symm ▸ rr))))).symm
    have s : w∈safe G p c := by
      intro i hi
      have m := sw (c-i) (by omega)
      rwa [LongHoleRoom.back,Nat.sub_sub_self hi] at m
    have wb := fill pc np t s rw'
    have wv := fill pc np f s rw'
    have wa := fill pc np h.reverse (fun i _ => s (c-i) (by omega)) wb.symm
    exact LongHoleCross.through pc hh h.path s h.first wa.symm wv.symm k.last k.miss
  have sr : r∈safe G p c := by
    intro i hi
    by_cases z : i=0
    · exact z.symm ▸ zero
    exact miss i (by omega) hi
  have ra := fill pc np h.reverse (fun i _ => sr (c-i) (by omega)) rb.symm
  exact LongHoleCross.through pc hh h.path sr h.first ra.symm rv.symm k.last k.miss

end LongHolePlain

theorem long_hole_unblocked_clean_replacement_exchange {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3)) {H K : Set V} {p : ℕ → V} {a b u v x r : V}
    (h : LongHoleCircuit.Rim G c H p a b) (k : LongHoleCircuit.Rim G c K p u v)
    (x0 : G.Adj x (p 0)) (x2 : G.Adj x (p 2))
    (off : ∀ i, 1 ≤ i → i≤c → i≠2 → ¬LongHoleTrace.near G x (p i))
    (xa : ¬LongHoleTrace.near G x a) (xb : ¬LongHoleTrace.near G x b)
    (xu : ¬LongHoleTrace.near G x u) (xv : ¬LongHoleTrace.near G x v)
    (xr : G.Adj x r) (l : LongHoleRoom.bad G p r c 0) : G.Adj a v ∧ G.Adj u b := by
  have miss (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c) : ¬LongHoleTrace.near G r (p i) := by
    intro hit
    apply l
    refine Op606Rotation.covered_win ⟨⟨i-1,by omega⟩,LongHoleTrace.flip ?_⟩
    simpa only [LongHoleRoom.roster,LongHoleRoom.pos,if_neg (by omega : ¬i-1<0),
      Nat.sub_add_cancel lo] using hit
  have rb := LongHolePlain.forceRear pc np h x0 x2 off xa xb xr miss
  have rv := LongHolePlain.forceRear pc np k x0 x2 off xu xv xr miss
  exact ⟨LongHolePlain.crossed pc hh un np h k l rb rv,
    LongHolePlain.crossed pc hh un np k h l rv rb⟩

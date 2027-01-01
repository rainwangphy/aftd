import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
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
# long_hole_unblocked_two_endpoint_escape

Topic: graphs   Node: 603312d37a11

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Assume a connected finite graph, c at least three, no hole longer than c+3, no blocked full path and two neighbors for every charged vertex on every hole of length c+3. Let S be a minimum connected full losing region off a path p with c vertices, and r in S losing against that path. Take any entrance a touching S and adjacent on p just to the first site. There is a hole in the order r,a,p,b with a charged x in S seeing r,b and missing a and p. A neighbor z of x sees exactly the two endpoints on p and is neither equal nor adjacent to r or b. This z defeats cops occupying r, b and the interior of p.
-/

namespace LongHoleGate
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c j : ℕ} {a b x r u v : V} {S T H : Set V}
set_option maxHeartbeats 2000000

theorem flanks (pc : 3 ≤ c) (h : Rim G c H p r b)
    (xr : G.Adj x r) (pj : 0<j) (lj : j<c) (l : bad G p x c j) :
    ∃ z, G.Adj z x ∧ ¬near G z r ∧ ¬near G z b ∧
      (∀ i, 2 ≤ i → i < c → ¬near G z (p i)) ∧
      bad G (front r (front b (LongHoleRoom.back p c))) z c 2 := by
  let q := front r (front b (LongHoleRoom.back p c))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c 2 q (σ i)
  have first (i : Fin c) (hi : i.val=0) : D i=r := by
    change q (pos 2 (f i).val) = r
    simp [pos,f,hi,q,front]
  have last (i : Fin c) (hi : i.val+1=c) : D i=b := by
    have t : (f i).val=1 := by dsimp [f]; split <;> omega
    change q (pos 2 (f i).val) = b
    rw [t]
    rfl
  have mid (i : Fin c) (lo : 0 < i.val) (hi : i.val+1<c) : D i=p (i.val+1) := by
    have t : (f i).val=c-i.val := if_neg lo.ne'
    change q (pos 2 (f i).val) = _
    rw [t,pos,if_neg (by omega),show c-i.val+1=c-(i.val+1)+1+1 by omega]
    change p (c-(c-(i.val+1)))=_
    rw [Nat.sub_sub_self hi.le]
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j p i) (D i) := by
    unfold LongHoleRoom.roster
    by_cases zero : i.val=0
    · rw [first i zero,zero,pos,if_pos pj]
      exact .inr h.first.1.symm
    rcases lt_or_eq_of_le (show i.val+1≤c from i.isLt) with hi|hi
    · rw [mid i (by omega) hi]
      apply LongHoleRoom.move h.path.walk <;> unfold pos <;> split <;> omega
    rw [last i hi,pos,if_neg (by omega),hi]
    exact .inr h.last.symm
  obtain ⟨z,zx,k,m⟩ := answer (by omega) l mv (by rw [first _ rfl];exact xr.symm)
  refine ⟨z,zx,?_,?_,?_,fun w => k (Op606Triangle.reindex σ w)⟩
  · have w := m ⟨0,by omega⟩
    rwa [first _ rfl] at w
  · have w := m ⟨c-1,by omega⟩
    rwa [last _ (by dsimp; omega)] at w
  intro i lo hi
  have w := m ⟨i-1,by omega⟩
  rw [mid _ (by dsimp; omega) (by dsimp; omega)] at w
  simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using w

end LongHoleGate

theorem long_hole_unblocked_two_endpoint_escape {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (dt : LongHoleRigid.dense G c)
    {S : Set V} {p : ℕ → V} {a u r : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (ga : LongHoleRoom.gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u) :
    ∃ b x z, x∈S ∧ LongHoleBeyond.charged G c x ∧ G.Adj x r ∧ G.Adj x b ∧
      x∈LongHoleRoom.safe G (LongHolePair.front a p) c ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) r b c)
        (LongHolePair.front a p) r b ∧ G.Adj z x ∧ ¬LongHoleTrace.near G z r ∧
      ¬LongHoleTrace.near G z b ∧ G.Adj z (p 0) ∧ G.Adj z (p (c-1)) ∧
      (∀ i, 1 ≤ i → i < c-1 → ¬LongHoleTrace.near G z (p i)) ∧
      LongHoleRoom.bad G (LongHolePair.front r (LongHolePair.front b
        (LongHoleRoom.back (LongHolePair.front a p) c))) z c 2 := by
  obtain ⟨ar,b,x,j,xs,cx,xr,xb,s,pj,jl,l,h⟩ :=
    LongHoleGate.enter G hc c pc hh un dt bs cs rm hr k ga hu au
  obtain ⟨z,zx,zr,zb,f,kz⟩ := LongHoleGate.flanks pc h xr pj jl l
  have off (i) (lo : 1 ≤ i) (hi : i < c-1) : ¬LongHoleTrace.near G z (p i) :=
    f (i+1) (by omega) (by omega)
  have one : LongHoleTrace.near G z (p 0) ∨ LongHoleTrace.near G z (p (c-1)) := by
    by_contra! no
    have h' := (h.reverse.shift pc).shift pc
    have sz : z∈LongHoleRoom.safe G (LongHolePair.front r (LongHolePair.front b
        (LongHoleRoom.back (LongHolePair.front a p) c))) c := by
      rintro (_|(_|i)) hi
      · exact zr
      · exact zb
      change ¬LongHoleTrace.near G z (LongHolePair.front a p (c-i))
      by_cases zi : i=0
      · rw [zi,Nat.sub_zero,show c=c-1+1 by omega]
        exact no.2
      exact f _ (by omega) (by omega)
    have e := (long_hole_unblocked_every_gap_charged G hc c pc hh un dt h' sz (by omega) kz).2.2.2.2.1
    have ident : LongHolePair.front b (LongHoleRoom.back (LongHolePair.front a p) c) c=p 0 := by
      have idx : ∀ i, LongHolePair.front b (LongHoleRoom.back (LongHolePair.front a p) c) (i+1) = LongHolePair.front a p (c-i) := fun _ => rfl
      have w := idx (c-1)
      rw [Nat.sub_add_cancel (show 1≤c by omega),show c-(c-1)=1 by omega] at w
      exact w
    rw [ident] at e
    exact no.1 (.inr e.symm)
  have adj (i) (hi : i≤c-1) (w : LongHoleTrace.near G z (p i)) : G.Adj z (p i) :=
    w.resolve_left (fun eq => rm.outside xs i hi (.inr (eq ▸ zx.symm)))
  have hit : G.Adj z (p 0) := by
    by_contra no
    have fst : ¬LongHoleTrace.near G z (p 0) := fun w => no (adj 0 (by omega) w)
    have backMiss (i) (hi : i < c-1) : ¬LongHoleTrace.near G z (p i) := by
      by_cases e : i=0
      · subst i
        exact fst
      exact off i (by omega) hi
    have g := LongHoleLocal.endGate (adj _ le_rfl (one.resolve_left fst)) backMiss
    exact zr (.inr (LongHoleGate.enter G hc c pc hh un dt bs cs
      (LongHoleRoom.reverseRoom rm) hr (LongHoleSquare.turn k) g xs zx).1)
  refine ⟨b,x,z,xs,cx,xr,xb,s,h,zx,zr,zb,hit,?_,off,kz⟩
  by_contra no
  have g : LongHoleRoom.gate G p (c-1) z := by
    refine ⟨hit,?_⟩
    intro i lo hi
    rcases lt_or_eq_of_le hi with lt|e
    · exact off i lo lt
    subst i
    exact fun w => no (adj _ le_rfl w)
  exact zr (.inr (LongHoleGate.enter G hc c pc hh un dt bs cs rm hr k g xs zx).1)

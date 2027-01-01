import AFTD.Prelude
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
# long_hole_unblocked_minimum_gate

Topic: graphs   Node: 324238723749

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Assume a connected finite graph, c at least three, no hole longer than c+3, no blocked full path and two neighbors for every charged vertex on every hole of length c+3. Let S be a minimum connected full losing region off a path p with c vertices, and r in S losing against that path. Take any entrance a touching S and adjacent on p just to the first site. Then a sees r. There is a hole in the order r,a,p,b with a charged vertex x in S seeing r,b and missing a and p. Also in S is a vertex y neither equal nor adjacent to r, seeing x,a,b.
-/

namespace LongHoleGate
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c j : ℕ} {a b x r u v : V} {S T : Set V}
set_option maxHeartbeats 1500000
variable [Fintype V] [DecidableRel G.Adj]

theorem complete (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (bs : base G c S) (cs : (G.induce S).Connected)
    (t : Branch G c S T p a) :
    ∃ v b, v∈S ∧ Rim G c (sites (front a p) v b c) (front a p) v b := by
  obtain ⟨b,u,d,hu,bu⟩ := LongHoleFork.opposite pc bs t
  have boundary : ∃ w∈T, ∃ v∈S, G.Adj v w ∧ v∉T := by
    by_contra no
    have cl : HolePacking.sealed G S T := by
      intro w hw v hv wv
      exact Classical.byContradiction (fun out => no ⟨w,hw,v,hv,wv.symm,out⟩)
    exact t.proper (Set.Subset.antisymm t.sub
      (LongHoleSquare.sealSubset cl Set.Subset.rfl cs (t.sub hu) hu))
  obtain ⟨w,hw,v,hv,vw,out⟩ := boundary
  obtain ⟨av,bv⟩ := wall pc hh t d hu bu hw hv vw out
  have g : gate G (front a p) c v := by
    refine ⟨av.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact t.parent.outside hv i (by omega)
  exact ⟨v,b,hv,t.room.path,g,d.1,d.2,bv.symm,fun _ => Iff.rfl⟩

theorem centerRim (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (dt : dense G c)
    (bs : base G c S) (cs : (G.induce S).Connected)
    (t : Branch G c S T p a) (hr : r∈S) (k : bad G p r c c) :
    ∃ b, Rim G c (sites (front a p) r b c) (front a p) r b := by
  obtain ⟨v,b,_,h⟩ := complete pc hh bs cs t
  have l : bad G (front a p) r c 0 := by
    have e : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,e]
  have lr := reverseBad l (Nat.zero_le c)
  rw [Nat.sub_zero] at lr
  obtain ⟨rb,ra⟩ := exactEnds hc pc hh un h.reverse (dt h.reverse) lr
  have g : gate G (front a p) c r := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using ra,?_⟩
    rintro (_|i) lo hi
    · omega
    exact t.parent.outside hr i (by omega)
  exact ⟨b,h.path,g,h.last,h.miss,rb,fun _ => Iff.rfl⟩

end LongHoleGate

theorem LongHoleGate.enter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (dt : LongHoleRigid.dense G c)
    {S : Set V} {p : ℕ → V} {a u r : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (ga : LongHoleRoom.gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u) :
    G.Adj a r ∧ ∃ b x j, x∈S ∧ LongHoleBeyond.charged G c x ∧ G.Adj x r ∧ G.Adj x b ∧
      x∈LongHoleRoom.safe G (LongHolePair.front a p) c ∧ 0<j ∧ j<c ∧
      LongHoleRoom.bad G (LongHolePair.front a p) x c j ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) r b c)
        (LongHolePair.front a p) r b := by
  obtain ⟨x,j,e,s,jc,l⟩ := LongHoleFork.fromFull pc un rm.path ga (rm.outside hr) k
  have xs : x∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => rm.closed _ hr _ (LongHoleFork.dropSafe pc s) d.symm)
  obtain ⟨T,_,t⟩ := LongHoleFork.getBranch pc rm ga hu au xs s jc l
  obtain ⟨b,h⟩ := LongHoleGate.centerRim hc pc hh un dt bs cs t hr k
  obtain ⟨pj,jl,cx,rx,bx,_⟩ :=
    long_hole_unblocked_every_gap_charged G hc c pc hh un dt h s jc l
  exact ⟨h.first.1.symm,b,x,j,xs,cx,rx.symm,bx.symm,s,pj,jl,l,h⟩

theorem long_hole_unblocked_minimum_gate {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (dt : LongHoleRigid.dense G c)
    {S : Set V} {p : ℕ → V} {a u r : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (ga : LongHoleRoom.gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u) :
    G.Adj a r ∧ ∃ b x y, x∈S ∧ LongHoleBeyond.charged G c x ∧ G.Adj x r ∧ G.Adj x b ∧
      x∈LongHoleRoom.safe G (LongHolePair.front a p) c ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) r b c)
        (LongHolePair.front a p) r b ∧
      y∈S ∧ ¬LongHoleTrace.near G y r ∧ G.Adj y x ∧ G.Adj y a ∧ G.Adj y b := by
  obtain ⟨ar,b,x,j,xs,cx,xr,xb,s,pj,jl,l,h⟩ :=
    LongHoleGate.enter G hc c pc hh un dt bs cs rm hr k ga hu au
  have shut := LongHoleRigid.shut hc pc hh un h (dt h) s xr.symm
  obtain ⟨y,yx,ya,yr,miss⟩ :=
    LongHoleRoom.force pc h.path h.first xr.symm l jl.le shut 0 pj
  have off (i) (hi : i<c-1) : ¬LongHoleTrace.near G y (p i) :=
    miss (i+1) (by omega) (by omega)
  have sy : y∈LongHoleRoom.safe G p (c-1) := by
    intro i hi hit
    rcases lt_or_eq_of_le hi with lt|e
    · exact off i lt hit
    subst i
    have gate := LongHoleLocal.endGate (hit.resolve_left
      (fun eq => rm.outside xs (c-1) le_rfl (.inr (eq ▸ yx.symm)))) off
    exact yr (.inr (LongHoleGate.enter G hc c pc hh un dt bs cs
      (LongHoleRoom.reverseRoom rm) hr (LongHoleSquare.turn k) gate xs yx).1)
  have gy : LongHoleRoom.gate G (LongHolePair.front a p) c y := by
    refine ⟨ya,?_⟩
    rintro (_|i) lo hi
    · omega
    exact sy i (by omega)
  have yb := LongHoleCross.through pc hh h.path s gy yx xb.symm h.last h.miss
  exact ⟨ar,b,x,y,xs,cx,xr,xb,s,h,rm.closed _ xs _ sy yx.symm,yr,yx,ya,yb⟩

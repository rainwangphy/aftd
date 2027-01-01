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
# long_hole_unblocked_every_gap_charged

Topic: graphs   Node: 26d87771832c

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite connected graph with no hole longer than c+3, suppose c is at least three, there is no blocked full path, and every charged vertex has at least two neighbors on every hole of length c+3. Given the path left by removing adjacent sites a,b of one such hole, consider any robber missing the entire path who defeats c guards with one vacancy on it. The vacancy is internal. That very robber is charged, is adjacent to both a and b, and admits no losing reply clear of the new path after shifting towards either one.
-/

namespace LongHoleRigid
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c j : ℕ} {a b x y r : V}
    {H : Set V}
set_option maxHeartbeats 1300000
variable [Fintype V] [DecidableRel G.Adj]

theorem shut (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : twice G c H)
    (s : r∈safe G p c) (ar : G.Adj a r) : block G p c a r := by
  intro j jc y yr sy l
  obtain ⟨D,hy,sub,cl,conn⟩ := HolePacking.region sy G
  have k := h.shift pc
  obtain ⟨z,hz,w⟩ := charge hc pc hh un (show mark G c c D from
    ⟨_,y,⟨k.path,sub,cl⟩,hy,.inr ⟨rfl,j,jc,l⟩⟩)
  have cz := (both k t w (sub hz)).2
  have gr : gate G (front a p) c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact s i (by omega)
  exact s _ le_rfl (.inr (cross pc hh k.path gr hy yr.symm sub conn hz cz.symm k.last k.miss))

theorem allCharged (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : dense G c)
    (s : r∈safe G p c) (jc : j≤c) (l : bad G p r c j) : charged G c r := by
  have i := interior hc pc hh un h (t h) s jc l
  obtain ⟨x,e,lx,_⟩ := align h.path.walk (le_refl c) l
  obtain ⟨y,d,ly,_⟩ := align h.reverse.path.walk (le_refl c) (reverseBad l jc)
  have k := together hc pc hh un h t lx ly
  have xr : G.Adj x r := e.resolve_left fun eq => s c le_rfl (.inr (eq ▸ k.last))
  have yr : G.Adj y r := d.resolve_left fun eq => s 0 (by omega) (.inr (eq ▸ k.first.1))
  have rm : Room G p (safe G p c) c := ⟨h.path,Set.Subset.rfl,fun _ _ _ w _ => w⟩
  have left := shut hc pc hh un k (t k) s yr
  have right := shut hc pc hh un k.reverse (t k) ((reverseRoom rm).outside s) xr
  have u := twoHigh pc rm k.first yr k.reverse.first xr s k.link l i.2 left right i.1
  exact ⟨u.1,p,y,x,j,h.path,s,i.1,i.2,l,k.first,k.reverse.first,yr,xr,k.link,lx,ly,left,right⟩

end LongHoleRigid

theorem long_hole_unblocked_every_gap_charged {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (t : LongHoleRigid.dense G c)
    {H : Set V} {p : ℕ → V} {a b r : V} (h : LongHoleCircuit.Rim G c H p a b)
    (s : r∈LongHoleRoom.safe G p c) {j : ℕ} (jc : j≤c) (l : LongHoleRoom.bad G p r c j) :
    0<j ∧ j<c ∧ LongHoleBeyond.charged G c r ∧ G.Adj a r ∧ G.Adj b r ∧
    LongHoleRoom.block G p c a r ∧ LongHoleRoom.block G (LongHoleRoom.back p c) c b r := by
  have i := LongHoleRigid.interior hc pc hh un h (t h) s jc l
  have k := LongHoleRigid.allCharged hc pc hh un h t s jc l
  have u := LongHoleRigid.both h (t h) k s
  have rm : LongHoleRoom.Room G p (LongHoleRoom.safe G p c) c :=
    ⟨h.path,Set.Subset.rfl,fun _ _ _ w _ => w⟩
  exact ⟨i.1,i.2,k,u.1,u.2,LongHoleRigid.shut hc pc hh un h (t h) s u.1,
    LongHoleRigid.shut hc pc hh un h.reverse (t h) ((LongHoleRoom.reverseRoom rm).outside s) u.2⟩

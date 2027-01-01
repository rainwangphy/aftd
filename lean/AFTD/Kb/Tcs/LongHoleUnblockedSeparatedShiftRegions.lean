import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedOppositeShiftContact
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
# long_hole_unblocked_separated_shift_regions

Topic: graphs   Node: 1ef27de1f765

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. Assume connectedness, no hole longer than c+3, no blocked full path, and at least two neighbors for each charged vertex on every hole of length c+3. In the pair of opposite shifts obtained inside a marked region, the two new regions can be chosen disjoint and anticomplete. Each also misses the minimum region.
-/

namespace LongHoleRigid
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleSides
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x : V}
    {U W S H : Set V}
set_option maxHeartbeats 1300000
variable [Fintype V] [DecidableRel G.Adj]
theorem apart (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (t : dense G c) (f : LongHoleSides.Pair G c p a b x H S U W) : ¬meets G U W := by
  intro m
  rcases f.overlap m with ⟨D,us,_,r,_⟩|⟨u,hu,v,hv,e,g,d,l⟩
  · obtain ⟨y,hy,k⟩ := f.right.nextCap
    have ay := (both f.rim (t f.rim) k (r.outside (us hy))).1
    exact f.right.room.outside hy 0 (by omega) (.inr ay.symm)
  have h : Rim G c (sites p v u c) p v u := ⟨f.rim.path,g,d,l,e,fun _ => Iff.rfl⟩
  obtain ⟨j,_,jc,k⟩ := f.gap
  obtain ⟨z,hz,cz⟩ := charge hc pc hh un
    (show mark G c c S from ⟨p,x,f.room,f.cap.1,.inr ⟨rfl,j,jc.le,k⟩⟩)
  have vz := (both h (t h) cz (f.room.outside hz)).1
  exact f.left.apart ⟨z,hz,v,hv,.inr vz.symm⟩

end LongHoleRigid

theorem long_hole_unblocked_separated_shift_regions {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (t : LongHoleRigid.dense G c)
    {m : ℕ} (D : Set V) (e : LongHoleLocal.mark G c m D) :
    ∃ p a b x H S U W, S ⊆ D ∧ LongHoleSides.Pair G c p a b x H S U W ∧
      ¬LongHoleSides.meets G U W := by
  obtain ⟨p,a,b,x,H,S,U,W,sd,f⟩ :=
    long_hole_unblocked_opposite_shift_contact G hc c pc hh un D e
  exact ⟨p,a,b,x,H,S,U,W,sd,f,LongHoleRigid.apart hc pc hh un t f⟩

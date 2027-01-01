import AFTD.Prelude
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

/-!
# long_hole_unblocked_shift_alignment

Topic: graphs   Node: 9a754f9571fb

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Suppose c is at least three, there is no hole longer than c+3, no outside vertex with exactly one neighbor on any induced cycle of length c+3 and no stopped full line. Let T be a connected component off the closed neighborhood of an induced path of c edges and let a private entrance at its first vertex touch T. A loss in T against the first c sites is equivalent to a loss in T against the line shifted one step through the entrance with one vacancy, with the robber clear of the entire shifted path. Each witness can be chosen at distance at most one from the other.
-/

namespace LongHoleEnd
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V}
    {T H : Set V} {a b r y : V}
set_option maxHeartbeats 1200000

theorem backInside [Fintype V] (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3))
    (w : Room G p T c) (conn : (G.induce T).Connected)
    (gu : gate G p c a) (hr : r∈T) (ar : G.Adj a r)
    (hy : y∈T) (ya : ¬near G y a) {z : V} (zy : near G z y)
    (off : ∀ i, i<c → ¬near G z (p i)) : z∈T := by
  rcases zy with eq|e
  · exact eq.symm ▸ hy
  apply w.closed _ hy _ _ e.symm
  intro i hi hit
  rcases hi.lt_or_eq with l|rfl
  · exact off i l hit
  have zc := hit.resolve_left fun eq => w.outside hy i le_rfl (.inr (eq ▸ e.symm))
  have az := LongHoleRoom.cross pc hh w.path gu hr ar w.outside conn hy e.symm zc off
  have h : Rim G i (sites p a z i) p a z :=
    ⟨w.path,gu,zc,off,az,fun _ => Iff.rfl⟩
  exact ya (.inr (LongHolePlain.fill pc np h.reverse ((reverseRoom w).outside hy) e))

end LongHoleEnd

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHoleEnd
set_option maxHeartbeats 1500000

theorem long_hole_unblocked_shift_alignment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {T : Set V} {p : ℕ → V} {a r : V}
    (w : LongHoleRoom.Room G p T c) (conn : (G.induce T).Connected)
    (gu : LongHoleRoom.gate G p c a) (hr : r∈T) (ar : G.Adj a r) :
    let q := LongHolePair.front a p
    (∀ x∈T, LongHoleRoom.bad G p x c c →
      ∃ y∈T, LongHoleTrace.near G y x ∧ y ∈ LongHoleRoom.safe G q c ∧
        ∃ j ≤ c, LongHoleRoom.bad G q y c j) ∧
    (∀ y∈T, y ∈ LongHoleRoom.safe G q c → ∀ j ≤ c, LongHoleRoom.bad G q y c j →
      ∃ x∈T, LongHoleTrace.near G x y ∧ LongHoleRoom.bad G p x c c) := by
  let q := front a p
  have path := extendPath pc w.path gu
  constructor
  · intro x hx l
    have short : Path G p (c-1) := ⟨w.path.walk,
      fun i hi => w.path.edge i (by omega),fun i j ij hi => w.path.far i j ij (by omega)⟩
    have g : gate G p (c-1) a := ⟨gu.1,fun i lo hi => gu.2 i lo (by omega)⟩
    have s : x ∈ safe G p (c-1) := fun i hi => w.outside hx i (by omega)
    obtain ⟨y,j,adj,sy,jc,ly⟩ := fromFull pc un short g s l
    have yt : y∈T := by
      rcases adj with eq|e
      · exact eq.symm ▸ hx
      apply w.closed _ hx _ _ e.symm
      intro i hi hit
      rcases hi.lt_or_eq with li|rfl
      · exact sy (i+1) li hit
      have yc := hit.resolve_left fun eq => w.outside hx i le_rfl (.inr (eq ▸ e.symm))
      exact sy 0 (by omega) (.inr
        (LongHoleRoom.cross pc hh w.path gu hr ar w.outside conn hx e.symm yc
          (fun j hj => sy (j+1) hj)).symm)
    exact ⟨y,yt,adj,sy,j,jc,ly⟩
  intro y hy sy j _ l
  obtain ⟨x,xy,lx,miss⟩ := align path.walk (Nat.zero_le c) l
  have xt := LongHoleEnd.backInside pc hh np w conn gu hr ar hy (sy 0 (by omega)) xy
    (fun i hi => miss (i+1) hi (by omega))
  have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  unfold bad at lx
  rw [eq] at lx
  exact ⟨x,xt,xy,lx⟩

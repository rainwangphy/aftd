import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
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
# long_hole_unblocked_endpoint_guards_shift

Topic: graphs   Node: 8eb08d2546bd

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let T be a connected component off the closed neighborhood of an induced path of c edges and let a private entrance at its first site touch T. Under the length, no-pendant and no-stop hypotheses, if the full line on the first c sites wins throughout T, then the full line shifted one step toward the entrance wins throughout the closed neighborhood of T. Any roster that can move to this shifted line in one step wins throughout T.
-/

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 1700000

theorem long_hole_unblocked_endpoint_guards_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {T : Set V} {p : ℕ → V} {u r : V}
    (room : LongHoleRoom.Room G p T c) (conn : (G.induce T).Connected)
    (gu : LongHoleRoom.gate G p c u) (hr : r∈T) (ur : G.Adj u r) :
    let L := LongHoleRoom.roster c c (LongHolePair.front u p)
    (∀ x∈T, CopsCanWinFrom G c (LongHoleRoom.roster c c p) x) →
    (∀ x∈T, ∀ y, LongHoleTrace.near G x y → CopsCanWinFrom G c L y) ∧
    ∀ x∈T, ∀ C : Fin c → V, (∀ i, LongHoleTrace.near G (C i) (L i)) →
      CopsCanWinFrom G c C x := by
  intro L missing
  let q := front u p
  have deny {x y : V} {j : ℕ} (hx : x∈T) (jc : j≤c) (yx : near G y x)
      (s : y∈safe G q c) (l : bad G q y c j) : False := by
    have hy : y∈T := by
      rcases yx with eq|e
      · exact eq.symm ▸ hx
      apply room.closed _ hx _ _ e.symm
      intro i hi hit
      rcases hi.lt_or_eq with li|rfl
      · exact s (i+1) li hit
      have yc := hit.resolve_left fun eq => room.outside hx i le_rfl (.inr (eq ▸ e.symm))
      exact s 0 (by omega) (.inr
        (LongHoleRoom.cross pc hh room.path gu hr ur room.outside conn hx e.symm yc
          (fun j hj => s (j+1) hj)).symm)
    obtain ⟨z,hz,_,lz⟩ := (long_hole_unblocked_shift_alignment G c pc hh un np
      room conn gu hr ur).2 y hy s j jc l
    exact lz (missing z hz)
  have path : Path G q c := extendPath pc room.path gu
  have all (x : V) (hx : x∈T) (y : V) (xy : near G x y) :
      CopsCanWinFrom G c (LongHoleRoom.roster c c q) y := by
    apply Classical.byContradiction
    intro lose
    have ly : bad G q y c c := lose
    have sy : y∈safe G q (c-1) := by
      intro i hi hit
      have lt : i<c := by omega
      apply ly
      refine Op606Rotation.covered_win ⟨⟨i,lt⟩,flip ?_⟩
      simpa only [LongHoleRoom.roster,pos,if_pos lt] using hit
    have ny : ¬y∈safe G q c := fun s =>
      deny hx le_rfl (flip xy) s ly
    have last : q c = p (c-1) := by
      change front u p c = _
      rw [show c=c-1+1 by omega]
      rfl
    have ct (z) (hz : z∈T) : ¬near G z (q c) := by
      rw [last]
      exact room.outside hz _ (by omega)
    have yc : G.Adj y (q c) := by
      by_contra miss
      apply ny
      intro i hi
      rcases lt_or_eq_of_le hi with lt|rfl
      · exact sy i (by omega)
      exact fun hit => miss (hit.resolve_left fun e => ct x hx (e ▸ xy))
    have edge := xy.resolve_left (fun eq => ct x hx (.inr (eq.symm ▸ yc)))
    let d := LongHoleRoom.back q c
    have short (z : V) (hz : z∈T) : z∈safe G d (c-1) := by
      intro i hi
      change ¬near G z (front u p (c-i))
      rw [show c-i=c-i-1+1 by omega]
      exact room.outside hz _ (by omega)
    have rm : Room G q (safe G q c) c := ⟨path,Set.Subset.rfl,fun _ _ _ hs _ => hs⟩
    have tail : d c=u := by simp only [d,LongHoleRoom.back,Nat.sub_self]; rfl
    have right : G.Adj r (d c) := by rw [tail]; exact ur.symm
    have ne (z) (hz : z∈T) : z≠d c := by
      rw [tail]
      intro eq
      exact room.outside hz 0 (by omega) (.inr (eq.symm ▸ gu.1))
    obtain ⟨t,ht,yt,tu⟩ := LongHoleShadow.common pc hh (reverseRoom rm).path
      conn (fun z hz => short z hz) hx edge (endGate yc (fun i hi => sy i (by omega))) hr right ne
    have gt : gate G q c t := by
      change G.Adj t (d c) at tu
      rw [tail] at tu
      refine ⟨tu,?_⟩
      rintro (_|i) lo hi
      · omega
      exact room.outside ht i (by omega)
    have rim : Rim G c (sites q t y c) q t y :=
      ⟨path,gt,yc,fun i hi => sy i (by omega),yt.symm,fun _ => Iff.rfl⟩
    obtain ⟨z,j,zy,sz,jc,k⟩ := LongHoleBeyond.gap pc (fun e => un e.1) path sy ly
    have yz := (zy.resolve_left (fun e => sz c le_rfl (.inr (e.symm ▸ yc)))).symm
    have zt := LongHolePlain.fill pc np rim.reverse (fun i _ => sz (c-i) (by omega)) yz
    exact deny ht jc (.inr zt) sz k
  refine ⟨all,?_⟩
  intro x hx C mv
  exact .step C x _ (fun i => (mv i).imp_left Eq.symm) (fun y e => all x hx y (e.imp_left Eq.symm))

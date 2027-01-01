import AFTD.Prelude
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
# long_hole_unblocked_shifted_line_guards_neighborhood

Topic: graphs   Node: 24fb182333aa

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three in a finite graph with no induced cycle longer than c+3, no pendant on an induced cycle of length c+3, and no blocked full path. Inside a minimum full region S take a minimum region T as in LongHoleShadow.Deep, clear of the whole hole closed around path p with sites 0 to c and losing with one gap on p. Suppose u touches T and sees only the first site on the path. The full roster L on u and path sites zero to c minus two wins against every robber in the closed neighborhood of T. Against a robber in T any initial deployment with each cop equal or adjacent to its assigned site in L wins as well.
-/

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {T : Set V} {x y z : V}
set_option maxHeartbeats 1500000

theorem common (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Path G p c)
    (conn : (G.induce T).Connected) (outside : T ⊆ safe G p (c-1))
    (hx : x∈T) (xy : G.Adj x y) (gy : gate G p c y) (hz : z∈T)
    (last : G.Adj z (p c)) (ne : ∀ t∈T, t≠p c) :
    ∃ t∈T, G.Adj y t ∧ G.Adj t (p c) := by
  by_contra no
  have safeOf {t : V} (ht : t∈T) (miss : ¬G.Adj t (p c)) : t∈safe G p c := by
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact outside ht i (by omega)
    exact fun e => miss (e.resolve_left (ne t ht))
  have sx := safeOf hx (fun e => no ⟨x,hx,xy.symm,e⟩)
  obtain ⟨U,xu,sub,cl,cu⟩ := HolePacking.region sx G
  have keep : HolePacking.sealed G T U := by
    intro w hw t ht wt
    refine cl _ hw _ (safeOf ht ?_) wt
    intro tc
    have yt := LongHoleRoom.cross pc hh h gy xu xy.symm sub cu hw wt tc
      (fun i hi => outside ht i (by omega))
    exact no ⟨t,ht,yt,tc⟩
  have zu := LongHoleSquare.sealSubset keep Set.Subset.rfl conn hx xu hz
  exact sub zu c le_rfl (.inr last)

end LongHoleShadow

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 1700000

theorem long_hole_unblocked_shifted_line_guards_neighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S T : Set V} {p : ℕ → V} {a b u r : V}
    (bs : LongHoleFork.base G c S)
    (w : LongHoleShadow.Deep G c S T p a b)
    (sm : LongHoleShadow.Min G c S T)
    (gu : LongHoleRoom.gate G p c u) (hr : r∈T) (ur : G.Adj u r) :
    let L := LongHoleRoom.roster c c (LongHolePair.front u p)
    (∀ x∈T, ∀ y, LongHoleTrace.near G x y → CopsCanWinFrom G c L y) ∧
    ∀ x∈T, ∀ C : Fin c → V, (∀ i, LongHoleTrace.near G (C i) (L i)) →
      CopsCanWinFrom G c C x := by
  let q := front u p
  have path : Path G q c := extendPath pc w.room.path gu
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
      LongHoleShadow.deny pc hh np bs w sm gu hr ur hx c le_rfl y (flip xy) s ly
    have last : q c = p (c-1) := by
      change front u p c = _
      rw [show c=c-1+1 by omega]
      rfl
    have ct (z) (hz : z∈T) : ¬near G z (q c) := by
      rw [last]
      exact w.room.outside hz _ (by omega)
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
      exact w.room.outside hz _ (by omega)
    have rm : Room G q (safe G q c) c := ⟨path,Set.Subset.rfl,fun _ _ _ hs _ => hs⟩
    have tail : d c=u := by simp only [d,LongHoleRoom.back,Nat.sub_self]; rfl
    have right : G.Adj r (d c) := by rw [tail]; exact ur.symm
    have ne (z) (hz : z∈T) : z≠d c := by
      rw [tail]
      intro eq
      exact w.room.outside hz 0 (by omega) (.inr (eq.symm ▸ gu.1))
    obtain ⟨t,ht,yt,tu⟩ := LongHoleShadow.common pc hh (reverseRoom rm).path
      w.conn (fun z hz => short z hz) hx edge (endGate yc (fun i hi => sy i (by omega))) hr right ne
    have gt : gate G q c t := by
      change G.Adj t (d c) at tu
      rw [tail] at tu
      refine ⟨tu,?_⟩
      rintro (_|i) lo hi
      · omega
      exact w.room.outside ht i (by omega)
    have rim : Rim G c (sites q t y c) q t y :=
      ⟨path,gt,yc,fun i hi => sy i (by omega),yt.symm,fun _ => Iff.rfl⟩
    obtain ⟨z,j,zy,sz,jc,k⟩ := LongHoleBeyond.gap pc (fun e => un e.1) path sy ly
    have yz := (zy.resolve_left (fun e => sz c le_rfl (.inr (e.symm ▸ yc)))).symm
    have zt := LongHolePlain.fill pc np rim.reverse (fun i _ => sz (c-i) (by omega)) yz
    exact LongHoleShadow.deny pc hh np bs w sm gu hr ur ht j jc z (.inr zt) sz k
  refine ⟨all,?_⟩
  intro x hx C mv
  exact .step C x _ (fun i => (mv i).imp_left Eq.symm) (fun y e => all x hx y (e.imp_left Eq.symm))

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
# long_hole_unblocked_two_gate_attack

Topic: graphs   Node: e8d09890bddd

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three in a finite graph with no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path. Inside a minimum full region S take a minimum region T as in LongHoleShadow.Deep, clear of the hole closed by a,b around the path p on sites zero to c. Suppose another pair u,v also closes p into such a hole, u sees x in T, and x escapes the roster on p with site j vacant, j less than c. For any k below j and m strictly between k and c, x has a neighbor y clear of both u and v, adjacent to at least two distinct sites among k,m,c and clear of the other path sites.
-/

open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork LongHoleCircuit
set_option maxHeartbeats 1800000

theorem long_hole_unblocked_two_gate_attack {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S T H : Set V} {p : ℕ → V} {a b u v x : V} {j : ℕ}
    (bs : LongHoleFork.base G c S)
    (w : LongHoleShadow.Deep G c S T p a b)
    (sm : LongHoleShadow.Min G c S T)
    (h : LongHoleCircuit.Rim G c H p u v)
    (hx : x∈T) (ux : G.Adj u x)
    (jc : j<c) (l : LongHoleRoom.bad G p x c j)
    (k m : ℕ) (kj : k<j) (km : k < m) (mc : m<c) :
    ∃ y, G.Adj y x ∧ ¬LongHoleTrace.near G y u ∧ ¬LongHoleTrace.near G y v ∧
      (∀ i≤c, LongHoleTrace.near G y (p i) → i=k ∨ i=m ∨ i=c) ∧
      ∃ i≤c, ∃ d≤c, d≠i ∧ G.Adj y (p i) ∧ G.Adj y (p d) := by
  let s (i : ℕ) := if i≤k then i-1 else if i < m then i else i+1
  let D (i : Fin c) := if i.val=0 then u else if i.val=c-1 then v else p (s i.val)
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j p i) (D i) := by
    change near G (p (pos j i.val)) _
    by_cases z : i.val=0
    · simpa only [D,if_pos z,pos,z,if_true,if_pos (show 0<j by omega)] using
        (show near G (p 0) u from .inr h.first.1.symm)
    by_cases en : i.val=c-1
    · rw [show pos j i.val=c by unfold pos; split <;> omega]
      simpa only [D,if_neg z,if_pos en] using (show near G (p c) v from .inr h.last.symm)
    simp only [D,if_neg z,if_neg en]
    apply LongHoleRoom.move h.path.walk <;> unfold pos s <;> split_ifs <;> omega
  obtain ⟨y,yx,ly,off⟩ := LongHolePair.answer (by omega) l mv (by simp [D,ux])
  have yu : ¬near G y u := by simpa [D] using off ⟨0,by omega⟩
  have yv : ¬near G y v := by simpa [D, show c-1≠0 by omega] using off ⟨c-1,by omega⟩
  have hits (i : ℕ) (hi : i≤c) (yi : near G y (p i)) : i=k ∨ i=m ∨ i=c := by
    by_contra! no
    let n := if i<k then i+1 else if i < m then i else i-1
    have hn : 0<n ∧ n<c-1 := by unfold n; split_ifs <;> omega
    have sn : s n=i := by unfold s n; split_ifs <;> omega
    apply off ⟨n,by omega⟩
    simpa only [D,if_neg hn.1.ne',if_neg hn.2.ne,sn] using yi
  refine ⟨y,yx,yu,yv,hits,?_⟩
  have outside : y∉T := by
    intro hy
    let f (i : Fin c) : Fin c := ⟨if i.val=c-1 then 0 else i.val+1,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i d e
      have z := congrArg Fin.val e
      dsimp only [f] at z
      apply Fin.ext
      split_ifs at z <;> omega
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    let L := LongHoleRoom.roster c c (front u p)
    have step (i : Fin c) : near G (D i) (L (σ i)) := by
      change near G (D i) (front u p (pos c (f i).val))
      rw [show pos c (f i).val=(f i).val from if_pos (f i).isLt]
      by_cases en : i.val=c-1
      · rw [show (f i).val=0 from if_pos en]
        change near G (D i) u
        simpa only [D,if_neg (show i.val≠0 by omega),if_pos en] using
          (show near G v u from .inr h.link.symm)
      rw [show (f i).val=i.val+1 from if_neg en]
      change near G (D i) (p i.val)
      by_cases z : i.val=0
      · simpa [D,z] using (show near G u (p 0) from .inr h.first.1)
      simp only [D,if_neg z,if_neg en]
      apply LongHoleRoom.move h.path.walk <;> unfold s <;> split_ifs <;> omega
    have ward := long_hole_unblocked_shifted_line_guards_neighborhood G c pc hh un np
      bs w sm h.first hx ux
    exact ly (.step D y (fun i => L (σ i)) (fun i => (step i).imp_left Eq.symm)
      (fun z e => Op606Triangle.reindex σ (ward.1 y hy z (e.imp_left Eq.symm))))
  obtain ⟨i,hi,yi⟩ : ∃ i≤c, G.Adj y (p i) := by
    by_contra! no
    apply outside
    apply w.room.closed _ hx _ _ yx.symm
    exact fun i hi e => no i hi (e.resolve_left (fun eq =>
      w.room.outside hx i hi (.inr (eq ▸ yx.symm))))
  have hp : p i ∈ H := (h.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩))
  obtain ⟨t,ht,ne,yt⟩ := LongHolePlain.second pc np h (p i) hp yi
  rcases (h.sites _).mp ht with rfl|rfl|⟨d,hd,rfl⟩
  · exact (yu (.inr yt)).elim
  · exact (yv (.inr yt)).elim
  exact ⟨i,hi,d,hd,fun eq => ne (congrArg p eq),yi,yt⟩

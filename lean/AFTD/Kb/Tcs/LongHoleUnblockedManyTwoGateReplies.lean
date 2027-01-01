import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleSharedGapNeighborDegree
import AFTD.Kb.Tcs.LongHoleUnblockedTwoGateAttack
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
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
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesAvoidedHole
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies

/-!
# long_hole_unblocked_many_two_gate_replies

Topic: graphs   Node: 3d33c034e42b

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three in a finite graph with no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path. Take a minimum region T as in LongHoleShadow.Deep inside a minimum full region S, avoiding a whole hole formed by closing path p on sites zero to c with a,b. Suppose x in T defeats a roster on p with a single interior gap. Suppose also that two neighbors u and v of x close p into a second such hole. Then x has degree at least c+3 and at least c minus one distinct neighbors that avoid the closed neighborhoods of u and v and see between two and three sites of p, with no additional contacts on p.
-/

namespace LongHoleShadow
open Finset
set_option maxHeartbeats 1000000

theorem cover {V : Type*} [Fintype V] {c j : ℕ} {Y : Set V} (R : V → ℕ → Prop)
    (pj : 0 < j)
    (two : ∀ y∈Y, ∃ i≤c, ∃ k≤c, i≠k ∧ R y i ∧ R y k)
    (left : ∀ k m, k < m → m < c → k < j →
      ∃ y∈Y, ∀ i≤c, R y i → i=k ∨ i=m ∨ i=c)
    (right : ∀ k m, 0 < k → k < m → m≤c → j < m →
      ∃ y∈Y, ∀ i≤c, R y i → i=0 ∨ i=k ∨ i=m) :
    c-1 ≤ Y.ncard := by
  let pool (I : Finset ℕ) := {y∈Y | ∀ i, 0 < i → i < c → R y i → i∈I}
  have bound (I : Finset ℕ) (sub : I ⊆ Ico 1 c) : I.card ≤ (pool I).ncard := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      by_cases big : 1 < I.card
      · obtain ⟨r,hr,s,hs,ne⟩ := Finset.one_lt_card.mp big
        obtain ⟨k,hk,m,hm,km⟩ : ∃ k∈I, ∃ m∈I, k < m :=
          (lt_or_gt_of_ne ne).elim (fun h => ⟨r,hr,s,hs,h⟩) (fun h => ⟨s,hs,r,hr,h⟩)
        obtain ⟨pk,_⟩ := mem_Ico.mp (sub hk)
        obtain ⟨_,mc⟩ := mem_Ico.mp (sub hm)
        obtain ⟨y,hy,e,he⟩ : ∃ y∈Y, ∃ e, (e=0 ∨ e=c) ∧
            ∀ i≤c, R y i → i=k ∨ i=m ∨ i=e := by
          by_cases kj : k < j
          · obtain ⟨y,hy,h⟩ := left k m km mc kj
            exact ⟨y,hy,c,.inr rfl,h⟩
          obtain ⟨y,hy,h⟩ := right k m pk km mc.le (by omega)
          exact ⟨y,hy,0,.inl rfl,fun i hi t => by have := h i hi t; omega⟩
        have mem (i : ℕ) (lo : 0 < i) (hi : i < c) (t : R y i) : i∈I := by
          rcases he.2 i hi.le t with eq|eq|eq
          · rwa [eq]
          · rwa [eq]
          rcases he.1 with eq'|eq' <;> omega
        obtain ⟨a,ac,b,bc,ab,ya,yb⟩ := two y hy
        obtain ⟨i,lo,hi,t⟩ : ∃ i, 0 < i ∧ i < c ∧ R y i := by
          have ha := he.2 a ac ya
          have hb := he.2 b bc yb
          by_cases ae : a=e
          · exact ⟨b,by omega,by omega,yb⟩
          exact ⟨a,by omega,by omega,ya⟩
        have im := mem i lo hi t
        have ss : pool (I.erase i) ⊂ pool I := by
          refine ⟨fun z hz => ⟨hz.1,fun n pn nc r => mem_of_mem_erase (hz.2 n pn nc r)⟩,?_⟩
          intro h
          exact (notMem_erase _ _) ((h (show y∈pool I from ⟨hy,mem⟩)).2 i lo hi t)
        have lt := Set.ncard_lt_ncard ss
        have step := ih _ (erase_ssubset im) ((erase_subset i I).trans sub)
        rw [card_erase_of_mem im] at step
        omega
      rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · exact Nat.zero_le _
      obtain ⟨pi,ic⟩ := mem_Ico.mp (sub hi)
      obtain ⟨y,hy,h⟩ := left 0 i pi ic pj
      have pos : 0 < (pool I).ncard := by
        refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,hy,?_⟩
        intro k pk kc t
        have := h k kc.le t
        rwa [show k=i by omega]
      omega
  have size := bound (Ico 1 c) (by exact fun _ h => h)
  rw [Nat.card_Ico] at size
  exact size.trans (Set.ncard_le_ncard (fun _ h => h.1))

end LongHoleShadow

open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork LongHoleCircuit
set_option maxHeartbeats 1200000

theorem long_hole_unblocked_many_two_gate_replies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S T H : Set V} {p : ℕ → V} {a b u v x : V} {j : ℕ}
    (bs : LongHoleFork.base G c S)
    (w : LongHoleShadow.Deep G c S T p a b)
    (sm : LongHoleShadow.Min G c S T)
    (h : LongHoleCircuit.Rim G c H p u v)
    (hx : x∈T) (ux : G.Adj u x) (vx : G.Adj v x)
    (pj : 0<j) (jc : j<c) (l : LongHoleRoom.bad G p x c j) :
    c+3 ≤ G.degree x ∧
    c-1 ≤ ({y : V | G.Adj y x ∧ ¬LongHoleTrace.near G y u ∧ ¬LongHoleTrace.near G y v ∧
      (∃ i≤c, ∃ d≤c, i≠d ∧ G.Adj y (p i) ∧ G.Adj y (p d)) ∧
      ∃ r s t : ℕ, ∀ i≤c, LongHoleTrace.near G y (p i) → i=r ∨ i=s ∨ i=t} : Set V).ncard := by
  constructor
  · have bl := LongHoleShadow.stop pc hh np bs w sm h.first hx ux hx
    have br := LongHoleShadow.stop pc hh np bs w.reverse sm h.reverse.first hx vx hx
    obtain ⟨z,d,xz,pd,dh,hit⟩ := LongHoleShadow.third pc hh np un bs sm w hx jc.le l
    have zp := (hit _ ((w.rim.sites _).mpr (.inr (.inr ⟨j,jc.le,rfl⟩)))).2.mpr (.inl rfl)
    have zd := (hit d dh).2.mpr (.inr rfl)
    rcases (w.rim.sites d).mp dh with eq|eq|⟨i,ic,rfl⟩
    · exact (w.rim.first.2 _ pj jc.le (.inr (eq ▸ pd.symm))).elim
    · exact (w.rim.miss _ jc (.inr (eq ▸ pd.symm))).elim
    exact long_hole_shared_gap_neighbor_degree G c pc w.room.path h.first ux h.reverse.first vx
      l pj jc bl br xz.symm zp ic (fun eq => pd.ne (congrArg p eq.symm)) zd
  apply LongHoleShadow.cover (fun y i => G.Adj y (p i)) pj
  · exact fun _ hy => hy.2.2.2.1
  · intro k m km mc kj
    obtain ⟨y,yx,yu,yv,hits,i,hi,d,hd,ne,yi,yd⟩ :=
      long_hole_unblocked_two_gate_attack G c pc hh un np bs w sm h hx ux jc l k m kj km mc
    exact ⟨y,⟨yx,yu,yv,⟨i,hi,d,hd,ne.symm,yi,yd⟩,k,m,c,hits⟩,fun i hi t => hits i hi (.inr t)⟩
  intro k m pk km mc jm
  obtain ⟨y,yx,yv,yu,hits,i,hi,d,hd,ne,yi,yd⟩ :=
    long_hole_unblocked_two_gate_attack G c pc hh un np bs w.reverse sm h.reverse hx vx
      (by omega : c-j<c) (reverseBad l jc.le) (c-m) (c-k) (by omega) (by omega) (by omega)
  have hit (r) (hr : r≤c) (yr : near G y (p r)) : r=0 ∨ r=k ∨ r=m := by
    have e := hits (c-r) (by omega) (by rwa [LongHoleRoom.back,show c-(c-r)=r by omega])
    omega
  exact ⟨y,⟨yx,yu,yv,⟨c-i,by omega,c-d,by omega,by omega,yi,yd⟩,0,k,m,hit⟩,
    fun i hi t => hit i hi (.inr t)⟩

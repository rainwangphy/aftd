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
import AFTD.Kb.Tcs.LongHoleCopBoundOfDegreeAndCommonNeighbors

/-!
# long_hole_shared_gap_neighbor_degree

Topic: graphs   Node: 2ccb46df9a14

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. An induced path p on sites zero to c is given. A robber at r defeats the roster on all sites except an interior site j. Each end has a gate seeing only that end of p and adjacent to r, and the corresponding shift through either gate is blocked at r against every vacancy. If some neighbor of r sees both site j and a different path site, then r has degree at least c+3.
-/

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal
set_option maxHeartbeats 1700000

theorem long_hole_shared_gap_neighbor_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3 ≤ c)
    {p : ℕ → V} {a b r t : V} {j h : ℕ}
    (path : LongHolePair.Path G p c) (ga : LongHoleRoom.gate G p c a) (ar : G.Adj a r)
    (gb : LongHoleRoom.gate G (LongHoleRoom.back p c) c b) (br : G.Adj b r)
    (l : LongHoleRoom.bad G p r c j) (pj : 0<j) (jc : j<c)
    (left : LongHoleRoom.block G p c a r)
    (right : LongHoleRoom.block G (LongHoleRoom.back p c) c b r)
    (tr : G.Adj t r) (tj : G.Adj t (p j)) (hc : h≤c) (hj : h≠j)
    (th : G.Adj t (p h)) : c+3 ≤ G.degree r := by
  classical
  have room : Room G p (safe G p c) c := ⟨path,Set.Subset.rfl,fun _ _ _ hy _ => hy⟩
  have rev := reverseBad l jc.le
  have revRoom := reverseRoom room
  have bc : G.Adj b (p c) := by simpa only [back,Nat.sub_zero] using gb.1
  have off (k) (lk : k<c) : ¬near G b (p k) := by
    have t := gb.2 (c-k) (by omega) (by omega)
    rwa [back,show c-(c-k)=k by omega] at t
  have wit (k) (kc : k≤c) (ne : k≠j) :
      ∃ y, G.Adj y r ∧ G.Adj y (p k) ∧ y≠a ∧
        ∀ i, i<c → i≠k → (0 < i ∨ k=c) → ¬near G y (p i) := by
    by_cases e : k=c
    · subst k
      exact ⟨b,br,bc,fun eq => off 0 (by omega) (.inr (eq.symm ▸ ga.1)),fun i li _ _ => off i li⟩
    rcases lt_or_gt_of_ne ne with lt|gt
    · obtain ⟨y,yr,yk,d,rest⟩ := force pc room.path ga ar l jc.le left k lt
      exact ⟨y,yr,yk,fun eq => d (.inl eq),fun i li ik _ => rest i li ik⟩
    obtain ⟨y,yr,yk,d,rest⟩ := force pc revRoom.path gb br rev (by omega) right (c-k) (by omega)
    rw [back,show c-(c-k)=k by omega] at yk
    refine ⟨y,yr,yk,fun eq => ga.2 k (by omega) kc (.inr (eq ▸ yk)),?_⟩
    intro i li ik h
    have z := rest (c-i) (by omega) (by omega)
    rwa [back,show c-(c-i)=i by omega] at z
  have hi (i : Fin c) : pos j i.val ≤ c := by unfold pos; split <;> omega
  have ne (i : Fin c) : pos j i.val ≠ j := by unfold pos; split <;> omega
  choose w wr wc wa rest using fun i : Fin c => wit _ (hi i) (ne i)
  have sep (i k : Fin c) (ik : pos j i.val < pos j k.val) : w i ≠ w k := by
    intro eq
    have u := hi k
    by_cases v : 0 < pos j i.val ∨ pos j k.val=c
    · exact rest k _ (by omega) (ne_of_lt ik) v (.inr (eq ▸ wc i))
    exact rest i _ (by omega) (ne_of_gt ik) (by omega) (.inr (eq.symm ▸ wc k))
  have inj : Function.Injective w := by
    intro i k e
    rcases lt_trichotomy (pos j i.val) (pos j k.val) with lt|eq|gt
    · exact (sep _ _ lt e).elim
    · apply Fin.ext
      unfold pos at eq
      split_ifs at eq <;> omega
    exact (sep _ _ gt e.symm).elim
  let C := LongHoleRoom.roster c j p
  obtain ⟨q,hq⟩ : ∃ q : Fin c, pos j q.val=h := by
    rcases lt_or_gt_of_ne hj with lt|gt
    · exact ⟨⟨h,by omega⟩,if_pos (by dsimp;omega)⟩
    exact ⟨⟨h-1,by omega⟩,by simp only [pos]; split <;> omega⟩
  obtain ⟨d,pd,nd⟩ : ∃ d : Fin c, 0<d.val ∧ d≠q := by
    by_cases e : q.val=1
    · exact ⟨⟨2,by omega⟩,by dsimp;omega,by intro eq; have := congrArg Fin.val eq; dsimp at this; omega⟩
    exact ⟨⟨1,by omega⟩,by dsimp;omega,fun eq => e (congrArg Fin.val eq.symm)⟩
  let B (i : Fin c) := if i=d then w i else C i
  have mv (i) : near G (C i) (B i) := by
    unfold B
    split
    · exact .inr (wc i).symm
    exact .inl rfl
  obtain ⟨x,xr,_,miss⟩ := LongHoleHistory.reply l mv ⟨d,by simp [B,wr]⟩
  have xa : x≠a := by
    intro e
    have nz : (⟨0,by omega⟩ : Fin c)≠d := by
      intro eq
      have := congrArg Fin.val eq
      dsimp at this
      omega
    apply miss ⟨0,by omega⟩
    rw [e,show B ⟨0,by omega⟩ = p 0 by simp [B,nz,C,LongHoleRoom.roster,pos,pj]]
    exact .inr ga.1
  have xt : x≠t := by
    intro e
    apply miss q
    rw [e,show B q=p h by simp [B,nd.symm,C,LongHoleRoom.roster,hq]]
    exact .inr th
  let U := Finset.univ.image w
  have sub : U ⊆ G.neighborFinset r := by
    intro y mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact (G.mem_neighborFinset _ _).mpr (wr i).symm
  have out : a ∉ U := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
    exact wa i eq
  have extra : t ∉ insert a U := by
    intro mem
    have ta : t≠a := fun eq => ga.2 j pj jc.le (.inr (eq ▸ tj))
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp mem).resolve_left ta)
    exact rest i j jc (ne i).symm (.inl pj) (.inr (eq.symm ▸ tj))
  have fresh : x ∉ insert t (insert a U) := by
    intro mem
    have hmem := (Finset.mem_insert.mp mem).resolve_left xt
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hmem).resolve_left xa)
    apply miss i
    rw [← eq]
    unfold B
    split
    · exact .inl rfl
    exact .inr (wc i)
  have bound := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr xr.symm)
    (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr tr.symm)
    (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr ar.symm) sub)))
  rw [G.card_neighborFinset_eq_degree,Finset.card_insert_of_notMem fresh,
    Finset.card_insert_of_notMem extra,Finset.card_insert_of_notMem out] at bound
  simp [U, Finset.card_image_of_injective _ inj] at bound
  omega

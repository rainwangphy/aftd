import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumEndpointAttack
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
import AFTD.Kb.Tcs.LongHoleFullRegionUncoveredExit
import AFTD.Kb.Tcs.LongHoleGateMissForcesCommonContacts
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
import AFTD.Kb.Tcs.LongHoleUnblockedEndpointGuardsShift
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
# long_hole_unblocked_first_gap_degree

Topic: graphs   Node: 31171856304a

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no hole longer than c+3, no vertex outside an induced (c+3)-cycle seeing just one site of it and no stopped full line. Let a,b close a path on sites zero to c into a hole of length c+3. A robber in a connected component off the closed neighborhood of this path sees a,b and loses for the cops on all path sites except j. Assume 0<j≤c and that the cops win throughout the component for every earlier vacancy. Then this robber has degree at least c+2.
-/

namespace LongHoleFirstGap
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c j : ℕ} {p : ℕ → V} {S T H : Set V} {x y a b r u : V}
set_option maxHeartbeats 1800000

omit [Fintype V] [DecidableRel G.Adj] in
theorem pivot (pc : 3≤c) (path : Path G p c) (ub : G.Adj u b)
    (l : bad G (front u (fun i => p (i+1))) y c c)
    (win : ∀ C : Fin c → V, (∀ i, near G (C i)
      (LongHoleRoom.roster c c (front b (LongHoleRoom.back p c)) i)) →
        CopsCanWinFrom G c C y) : False := by
  let q := front b (LongHoleRoom.back p c)
  let s := front u (fun i => p (i+1))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c c s (σ i)
  have first (i : Fin c) (hi : i.val=0) : D i=u := by
    change s (pos c (f i).val) = u
    rw [pos,if_pos (f i).isLt,show (f i).val=0 from if_pos hi]; rfl
  have rest (i : Fin c) (hi : 0 < i.val) : D i=p (c-i.val) := by
    change s (pos c (f i).val) = _
    rw [pos,if_pos (f i).isLt,show (f i).val=c-i.val from if_neg hi.ne']
    generalize he : c-i.val = t
    cases t with
    | zero => omega
    | succ t => rfl
  apply l
  suffices v : CopsCanWinFrom G c D y by
    simpa only [D,Equiv.apply_symm_apply] using Op606Triangle.reindex σ.symm v
  apply win D
  intro i
  change near G (D i) (q (pos c i.val))
  rw [pos,if_pos i.isLt]
  by_cases zero : i.val=0
  · rw [first i zero,zero]
    exact .inr ub

  rw [rest i (by omega)]
  obtain ⟨_|i,hi⟩ := i
  · exact (zero rfl).elim
  change near G (p (c-(i+1))) (p (c-i))
  rw [show c-i=c-(i+1)+1 by omega]
  exact path.walk _

theorem first (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (room : Room G p T c) (conn : (G.induce T).Connected)
    (h : Rim G c H p a b) (hr : r∈T) (ar : G.Adj a r) (br : G.Adj b r)
    (l : bad G p r c j) (pj : 0<j)
    (wins : ∀ z∈T, CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back p c)) z) :
    ∃ y, G.Adj y r ∧ G.Adj y (p 0) ∧ y≠a ∧
      ∀ i, i<c → i≠0 → ¬near G y (p i) := by
  let s := front a (fun i => p (i+1))
  let D := LongHoleRoom.roster c c s
  have zero : D ⟨0,by omega⟩ = a := by
    simp only [D,LongHoleRoom.roster,pos,if_pos (show 0<c by omega)]; rfl
  have rest (i : Fin c) (hi : 0 < i.val) : D i = p i.val := by
    rw [show D i=s (pos c i.val) from rfl,pos,if_pos i.isLt]
    obtain ⟨_|i,hi'⟩ := i
    · exact (Nat.lt_irrefl 0 hi).elim
    rfl
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j p i) (D i) := by
    by_cases z : i.val=0
    · have e : i = ⟨0,by omega⟩ := Fin.ext z
      rw [e,zero,LongHoleRoom.roster,pos,if_pos pj]
      exact .inr h.first.1.symm
    rw [rest i (by omega)]
    apply LongHoleRoom.move h.path.walk <;> unfold pos <;> split <;> omega
  obtain ⟨y,yr,ly,m⟩ := LongHolePair.answer (by omega) l mv (by rw [zero]; exact ar)
  have ya := m ⟨0,by omega⟩
  rw [zero] at ya
  have off (i : ℕ) (hi : i<c) (ne : i≠0) : ¬near G y (p i) := by
    have w := m ⟨i,hi⟩
    rwa [rest ⟨i,hi⟩ (by dsimp; omega)] at w
  refine ⟨y,yr,?_,fun eq => ya (.inl eq),off⟩
  by_contra no
  have sy : y∈safe G (front a p) c := by
    rintro (_|i) hi
    · exact ya
    by_cases z : i=0
    · subst i
      exact fun e => no (e.resolve_left (fun eq => ya (.inr (eq.symm ▸ h.first.1.symm))))
    exact off i (by omega) z
  have yt := LongHoleCircuit.confine pc hh h room conn hr ar r hr y sy yr.symm
  have win := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np (reverseRoom room)
    conn (endGate h.last h.miss) hr br wins).2 y yt
  exact LongHoleFirstGap.pivot pc h.path h.link ly win

end LongHoleFirstGap

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_first_gap_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c j : ℕ} {p : ℕ → V} {T H : Set V} {r a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (room : LongHoleRoom.Room G p T c) (conn : (G.induce T).Connected)
    (h : LongHoleCircuit.Rim G c H p a b) (hr : r∈T) (ar : G.Adj a r) (br : G.Adj b r)
    (l : LongHoleRoom.bad G p r c j) (pj : 0<j) (jc : j≤c)
    (least : ∀ k<j, ∀ y∈T, ¬LongHoleRoom.bad G p y c k) : c+2 ≤ G.degree r := by
  have ga := h.first
  have gb := endGate h.last h.miss
  have rev := reverseBad l jc
  have revRoom := reverseRoom room
  have bc := h.last
  have off := h.miss
  have wins (z) (hz : z∈T) :
      CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back p c)) z := by
    by_contra k
    have w := reverseBad (show bad G (LongHoleRoom.back p c) z c c from k) le_rfl
    rw [Nat.sub_self] at w
    have eq : LongHoleRoom.roster c 0 (LongHoleRoom.back (LongHoleRoom.back p c) c) =
        LongHoleRoom.roster c 0 p := by
      funext i
      simp only [LongHoleRoom.roster,pos,if_neg (show ¬i.val<0 by omega),LongHoleRoom.back]
      rw [Nat.sub_sub_self (show i.val+1≤c by omega)]
    exact least 0 pj z hz (by rwa [bad,eq] at w)
  have right : LongHoleRoom.block G (LongHoleRoom.back p c) c b r := by
    intro i hi y yr sy ly
    have yt := LongHoleCircuit.confine pc hh h.reverse revRoom conn hr br r hr y sy yr.symm
    obtain ⟨v,hv,_,kl⟩ := (long_hole_unblocked_shift_alignment G c pc hh un np
      revRoom conn gb hr br).2 y yt sy i hi ly
    exact kl (wins v hv)
  have wit (k) (kc : k≤c) (ne : k≠j) :
      ∃ y, G.Adj y r ∧ G.Adj y (p k) ∧ y≠a ∧
        ∀ i, i<c → i≠k → (0 < i ∨ k=c) → ¬near G y (p i) := by
    by_cases e : k=c
    · subst k
      exact ⟨b,br,bc,fun eq => off 0 (by omega) (.inr (eq.symm ▸ ga.1)),fun i li _ _ => off i li⟩
    rcases lt_or_gt_of_ne ne with lt|gt
    · by_cases zero : k=0
      · subst k
        obtain ⟨y,yr,y0,ne,rest⟩ :=
          LongHoleFirstGap.first pc hh un np room conn h hr ar br l pj wins
        exact ⟨y,yr,y0,ne,fun i li ik _ => rest i li ik⟩
      obtain ⟨y,e,ly,m⟩ := align h.path.walk kc l
      have yk : G.Adj y (p k) := by
        by_contra no
        have sy : y∈safe G p c := by
          intro i hi
          by_cases eq : i=k
          · subst i
            exact fun f => no (f.resolve_left (fun w => room.outside hr k kc (w ▸ flip e)))
          exact m i hi eq
        exact least k lt y (e.elim (fun w => w.symm ▸ hr)
          (fun d => room.closed _ hr _ sy d.symm)) ly
      have yr := e.resolve_left (fun w => room.outside hr k kc (.inr (w ▸ yk)))
      exact ⟨y,yr,yk,fun eq => ga.2 k (by omega) kc (.inr (eq ▸ yk)),fun i li ik _ => m i li.le ik⟩
    obtain ⟨y,yr,yk,d,rest⟩ := LongHoleRoom.force pc revRoom.path gb br rev (by omega) right (c-k) (by omega)
    rw [LongHoleRoom.back,show c-(c-k)=k by omega] at yk
    refine ⟨y,yr,yk,fun eq => ga.2 k (by omega) kc (.inr (eq ▸ yk)),?_⟩
    intro i li ik h
    have z := rest (c-i) (by omega) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at z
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
  have z : LongHoleRoom.roster c j p ⟨0,by omega⟩=p 0 := by simp [LongHoleRoom.roster,pos,show 0<j by omega]
  exact LongHoleRoom.count pc l ar (by rw [z]; exact ga.1) w inj wa wr wc

import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedLocalLossPersistence
import AFTD.Kb.Tcs.LongHoleUnblockedGainForcesShortcutOnSameHole
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapForcesReverseShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthWithoutMinimality
import AFTD.Kb.Tcs.LongHoleUnblockedEntranceIsPrivateToRegion
import AFTD.Kb.Tcs.LongHoleUnblockedShiftHasOneNewLosingRegion
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumBranchForcesAllSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesFrontGain
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateExcludesFullLosses
import AFTD.Kb.Tcs.LongHoleUnblockedCommonCapCenters
import AFTD.Kb.Tcs.LongHoleUnblockedCoreGrowth
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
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
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_growth_on_losing_replies

Topic: graphs   Node: f55f8d2d8f43

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle and no stopped full line. With sites of an induced path P numbered 1 through c, mark a vertex if it defeats the c cops in a deployment on an induced path of c+1 sites containing sites 2 through c-1 of P. The deployment leaves one vacancy. If this vacancy is internal, the vertex must also be clear of the whole path. Take a set A outside the closed neighborhood of P. Suppose every marked vertex outside A touching A and clear of sites 2 through c sees every member of A. If A is nonempty and every member closes the same two end gates to an induced (c+3)-cycle through P, there is a u in A such that cops on u and 2 through c win against every starting vertex in A.
-/

namespace LongHoleLive
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2700000
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {R A H : Set V} {x y u v z w a b n : V}
omit [Fintype V] [DecidableRel G.Adj] in
theorem witness (pc : 3≤c) (un : ¬stopped G c)
    (ab : ∀ z∈R, G.Adj a z) (at' : LongHoleStock.tail G p c a)
    (stb : LongHoleLive.Closed G p c R)
    (path : Path G p (c-1))
    (hx : x∈R) (l : bad G (front y (fun i => p (i+1))) x c c)
    (yn : G.Adj y n)
    (n1 : G.Adj n (p 1)) (rest : ∀ i, 2 ≤ i → i ≤ c-1 → ¬LongHoleTrace.near G n (p i)) :
    ∃ t, (∀ v∈R, G.Adj t v) ∧ LongHoleStock.tail G p c t ∧ ¬LongHoleTrace.near G t n := by
  by_contra! all
  let q := front n (fun i => p (i+1))
  let D := LongHoleRoom.roster c c q
  have zero : D ⟨0,by omega⟩ = n := by
    simp only [D,q,LongHoleRoom.roster,pos,if_pos (show 0<c by omega)]; rfl
  have site (i : ℕ) (lo : 1 ≤ i) : q i=p i := by
    obtain _|i := i
    · omega
    rfl
  have mv (i : Fin c) : near G (LongHoleRoom.roster c c (front y (fun i => p (i+1))) i) (D i) := by
    rw [LongHoleRoom.roster,pos,if_pos i.isLt]
    change near G _ (q (pos c i.val))
    rw [pos,if_pos i.isLt]
    obtain ⟨_|i,hi⟩ := i
    · exact .inr yn
    exact .inl rfl
  obtain ⟨t,tx,k⟩ : ∃ t, near G t x ∧ ¬CopsCanWinFrom G c D t := by
    by_contra! win
    exact l (.step _ _ D (fun i => (mv i).imp_left Eq.symm)
      (fun r e => win r (e.imp_right SimpleGraph.Adj.symm)))
  have st : t∈safe G q (c-1) := by
    intro i hi hit
    have lt : i<c := by omega
    apply k
    refine Op606Rotation.covered_win ⟨⟨i,lt⟩,flip ?_⟩
    simpa only [D,LongHoleRoom.roster,pos,if_pos lt] using hit
  have hq : Path G q (c-1) := by
    refine ⟨frontLine n1 (fun i => path.walk (i+1)),?_,?_⟩
    · rintro (_|i) hi
      · exact n1
      exact path.edge (i+1) (by omega)
    rintro (_|i) (_|k) lo hi <;> try omega
    · exact rest (k+1) (by omega) hi
    exact path.far (i+1) (k+1) (by omega) (by omega)

  have an : near G a n := all a ab at'
  have ga : gate G q (c-1) a := by
    have edge := an.resolve_left (fun e => at' 1 (by omega) (by omega) (.inr (e.symm ▸ n1)))
    refine ⟨edge,?_⟩
    intro i lo hi
    rw [site i lo]
    exact at' i lo hi
  have f := pushPath pc hq ga
  have sp : span p (front a q) c := fun i lo hi => ⟨i+1,by omega,site i lo⟩
  have enter (u v) (hu : u∈R) (vu : near G v u) (sv : v∈safe G q (c-1))
      (mv : marked G p c v) : v∈R := by
    have tailv : LongHoleStock.tail G p c v := fun i lo hi => by
      rw [← site i lo]
      exact sv i hi
    by_contra out
    apply sv 0 (by omega)
    apply all v _ tailv
    intro r ar
    exact Classical.byContradiction (fun nvr => out (stb.step hu ar vu nvr tailv mv))
  have loss : bad G (front a q) t c 0 := by
    have ro : LongHoleRoom.roster c 0 (front a q) = D := by
      funext i
      unfold D LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,ro]
  have tr := enter x t hx tx st ⟨_,_,f,sp,Nat.zero_le c,loss,.inl rfl⟩
  obtain ⟨w,j,wt,sw,jc,lw⟩ := fromFull pc un hq ga st k
  have wr := enter t w tr wt (dropSafe pc sw) ⟨_,_,f,sp,jc,lw,.inr (.inr sw)⟩
  exact sw 0 (by omega) (.inr (ab w wr).symm)

omit [Fintype V] in
theorem increase (pc : 3≤c)
    (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H (front a p) u b)
    (stb : LongHoleLive.Closed G p c A) (au : u∈A) (ay : y∈A) (yb : G.Adj y b)
    (allx : ∀ k∈A, G.Adj k a)
    (l : bad G (front u (fun i => p (i+1))) y c c) :
    ∃ v, G.Adj y v ∧ ¬near G v u ∧ G.Adj v (p 1) ∧
      ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i) := by
  let t := front b (LongHoleRoom.back (front a p) c)
  let q := front u t
  have hq := (h.reverse.shift pc).shift pc
  have site (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : q (c-i+1) = p i := by
    rw [show c-i+1 = (c-i-1)+1+1 by omega]
    change front a p (c-(c-i-1)) = p i
    rw [show c-(c-i-1)=i+1 by omega]; rfl
  have endq : q c = p 1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using site 1 (by omega) (by omega)
  have endt : t c=p 0 := by
    have step (i : ℕ) : t (i+1)=front a p (c-i) := rfl
    have w := step (c-1)
    rw [show c-1+1=c by omega,show c-(c-1)=1 by omega] at w
    exact w
  let idx (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective idx := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [idx] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp inj)
  have initial : bad G q y c 1 := by
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (idx i).val) = front u (fun j => p (j+1)) (pos c i.val)
      simp only [pos, if_pos i.isLt]
      by_cases z : i.val=0
      · simp [idx,z,q,front]
      have fi : (idx i).val = c-i.val := if_neg z
      rw [fi,if_neg (by omega),site i.val (by omega) (by omega)]
      rw [show i.val=i.val-1+1 by omega]; rfl
    intro win
    have w := Op606Triangle.reindex σ win
    rw [eq] at w
    exact l w
  obtain ⟨v,e,k,off⟩ := align hq.path.walk (le_refl c) initial
  have miss (i : ℕ) (hi : i<c) : ¬near G v (q i) := off i hi.le hi.ne
  have vu : ¬near G v u := miss 0 (by omega)
  have vb : ¬near G v b := miss 1 (by omega)
  have yv : G.Adj y v := (e.resolve_left (fun eq => vb (.inr (eq.symm ▸ yb)))).symm
  have tail (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
    rw [← site i (by omega) hi]
    exact miss (c-i+1) (by omega)
  have mv : marked G p c v :=
    ⟨_,_,hq.path,fun i lo hi => ⟨c-i+1,by omega,site i lo hi.le⟩,le_rfl,k,.inr (.inl rfl)⟩
  have v1 : G.Adj v (p 1) := by
    by_contra no
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
      by_cases z : i=1
      · subst i
        exact fun w => no (w.resolve_left (fun eq =>
          stb.clear ay 1 (by omega) (.inr (eq ▸ yv))))
      exact tail i (by omega) hi
    have av : G.Adj v a := allx v (stb.step ay au (.inr yv.symm) (fun e => vu (.inr e)) rest mv)
    exact vu (.inr (LongHolePlain.pull pc np h
      (fun i hi => stb.clear (stb.step ay au (.inr yv.symm) (fun e => vu (.inr e)) rest mv)
        i (by omega)) av vb))
  exact ⟨v,yv,vu,v1,tail⟩

end LongHoleLive

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHoleLive
set_option maxHeartbeats 2800000

theorem long_hole_unblocked_growth_on_losing_replies {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {A : Set V} {a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (path : LongHolePair.Path G p (c-1))
    (stb : LongHoleLive.Closed G p c A) (ne : A.Nonempty)
    (cycle : ∀ u∈A, LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) u b c)
      (LongHolePair.front a p) u b)
    (reply : ∀ u∈A, ∃ y∈A, LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c) :
    False := by
  classical
  let M (u : V) := {v | G.Adj u v ∧ G.Adj v (p 1) ∧
    ∀ i, 2 ≤ i → i≤c-1 → ¬near G v (p i)}
  let D := Finset.univ.filter (· ∈ A)
  have nd : D.Nonempty := by
    obtain ⟨k,hk⟩ := ne
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨u,mem,top⟩ := Finset.exists_max_image D (fun k => (M k).ncard) nd
  have au : u∈A := (Finset.mem_filter.mp mem).2
  obtain ⟨y,ay,ly⟩ := reply u au
  have aa : ∀ k∈A, G.Adj a k := fun k hk => (cycle k hk).first.1.symm
  have atail : LongHoleStock.tail G p c a := (LongHoleShared.entrance pc (cycle u au)).2
  have sub : M u ⊆ M y := by
    rintro n ⟨e,n1,rest⟩
    obtain ⟨w,ww,tw,miss⟩ := LongHoleLive.witness pc un aa atail stb path ay ly e n1 rest
    exact ⟨long_hole_unblocked_local_loss_persistence pc hh un np path stb au ay ww tw ly ⟨n1,miss,rest⟩ e,n1,rest⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))
  obtain ⟨n,yn,nu,n1,rest⟩ := LongHoleLive.increase pc np (cycle u au) stb au ay
    (cycle y ay).link (fun k hk => (aa k hk).symm) ly
  have hm : n∈M y := ⟨yn,n1,rest⟩
  rw [← eq] at hm
  exact nu (.inr hm.1.symm)

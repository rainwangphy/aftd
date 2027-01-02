import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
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
# long_hole_unblocked_core_growth

Topic: graphs   Node: 28953b31ce0a

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Let A be a nonempty subset of a minimum full losing region S. Suppose every point of A closes a,P,b into a longest hole, with P an induced path on c sites. Suppose every vertex outside A touching A and clear of sites 2 through c sees all of A. Some u in A has the property that cops stationed on u and sites 2 through c win throughout A.
-/

namespace LongHoleGroup
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2300000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S R : Set V} {x y u n : V}

theorem witness (pc : 3≤c) (bs : base G c S) (rs : R ⊆ S)
    (path : Path G p (c-1))
    (hx : x∈R) (l : bad G (front y (fun i => p (i+1))) x c c)
    (hy : y∈R) (yn : G.Adj y n)
    (n1 : G.Adj n (p 1)) (rest : ∀ i, 2 ≤ i → i ≤ c-1 → ¬LongHoleTrace.near G n (p i)) :
    ∃ t ∈ LongHoleStock.exits G p c R, ¬LongHoleTrace.near G t n := by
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
  have keepRegion : HolePacking.sealed G (safe G q (c-1)) R := by
    intro s hs r sr e
    by_contra out
    apply sr 0 (by omega)
    apply all r
    refine ⟨out,?_,s,hs,e⟩
    intro i lo hi
    rw [← site i lo]
    exact sr i hi
  have tr : t∈R := tx.elim (fun eq => eq.symm ▸ hx) (fun e => keepRegion _ hx _ st e.symm)
  have hq : Path G q (c-1) := by
    refine ⟨frontLine n1 (fun i => path.walk (i+1)),?_,?_⟩
    · rintro (_|i) hi
      · exact n1
      exact path.edge (i+1) (by omega)
    rintro (_|i) (_|k) lo hi <;> try omega
    · exact rest (k+1) (by omega) hi
    exact path.far (i+1) (k+1) (by omega) (by omega)
  obtain ⟨U,tu,sub,cl,conn⟩ := HolePacking.region st G
  have room : Room G q U (c-1) := ⟨hq,sub,cl⟩
  have ur := LongHoleSquare.sealSubset keepRegion sub conn tu tr
  have us := ur.trans rs
  have loss : quiet G c (c-1) q t := by
    have eq : hold c (c-1) q = D := by
      funext i
      simp only [hold,D,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  have eq := Set.eq_of_subset_of_ncard_le us
    (bs U (c-1) us ⟨by omega,q,t,room,tu,loss⟩).1
  have yu : y∈U := eq.symm ▸ rs hy
  exact sub yu 0 (by omega) (.inr yn)

end LongHoleGroup

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleStock
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_core_growth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S A : Set V} {a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (sc : A ⊆ S)
    (path : LongHolePair.Path G p (c-1))
    (stb : LongHoleStock.Stable G p c A) (ne : A.Nonempty)
    (cycle : ∀ u∈A, LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) u b c)
      (LongHolePair.front a p) u b)
    (reply : ∀ u∈A, ∃ y∈A, LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c) :
    False := by
  have sealed : ∀ u∈A, ∀ ⦃s t⦄, s∈A → G.Adj s t → ¬G.Adj t u → LongHoleStock.tail G p c t → t∈A :=
    fun _ au _ _ hs st tu rest => stb.step hs au (.inr st.symm) tu rest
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
  have sub : M u ⊆ M y := by
    rintro n ⟨e,n1,rest⟩
    obtain ⟨w,⟨out,tw,z,hz,zw⟩,miss⟩ :=
      LongHoleGroup.witness pc bs sc path ay ly au e n1 rest
    have ww (k) (ak : k∈A) : G.Adj w k := by
      by_contra neg
      exact out (sealed k ak hz zw neg tw)
    exact ⟨long_hole_unblocked_stock_persists pc hh un np bs sc Set.Subset.rfl path stb au ay
      (sealed u au) ww tw ly ⟨n1,miss,rest⟩ e,n1,rest⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))
  obtain ⟨n,yn,nu,n1,rest⟩ := LongHoleStock.increase pc np (cycle u au) stb au ay
    (cycle y ay).link (fun k hk => (aa k hk).symm) ly
  have hm : n∈M y := ⟨yn,n1,rest⟩
  rw [← eq] at hm
  exact nu (.inr hm.1.symm)

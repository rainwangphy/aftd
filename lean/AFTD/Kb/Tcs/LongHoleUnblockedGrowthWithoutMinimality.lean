import AFTD.Prelude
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
# long_hole_unblocked_growth_without_minimality

Topic: graphs   Node: 30c73b5f7477

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. Fix a path P with c sites. Take a nonempty set A of vertices closing a,P,b to an induced (c+3)-cycle. Suppose every vertex outside A touching A and clear of sites 2 through c sees all of A. Then for some u in A the cops on u and sites 2 through c win throughout A. No minimality assumption on a losing region is required.
-/

namespace LongHoleFree
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2300000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S R : Set V} {x y u n a b v : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem witness (pc : 3≤c) (un : ¬stopped G c)
    (ab : ∀ z∈R, G.Adj a z) (at' : LongHoleStock.tail G p c a)
    (outa : a∉R)
    (path : Path G p (c-1))
    (hx : x∈R) (l : bad G (front y (fun i => p (i+1))) x c c)
    (yn : G.Adj y n)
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

  have an : near G a n := all a ⟨outa,at',x,hx,(ab x hx).symm⟩
  have ga : gate G q (c-1) a := by
    have edge := an.resolve_left (fun e => at' 1 (by omega) (by omega) (.inr (e.symm ▸ n1)))
    refine ⟨edge,?_⟩
    intro i lo hi
    rw [site i lo]
    exact at' i lo hi
  obtain ⟨w,j,wt,sw,_,_⟩ := fromFull pc un hq ga st k
  have wr := wt.elim (fun e => show w∈R from e.symm ▸ tr)
    (fun e => keepRegion _ tr _ (dropSafe pc sw) e.symm)
  exact sw 0 (by omega) (.inr (ab w wr).symm)


omit [Fintype V] [DecidableRel G.Adj] in
theorem rear {r : V} (pc : 3≤c) (un : ¬stopped G c)
    (ga : gate G p c a) (sees : ∀ z∈R, G.Adj a z)
    (w : Room G p R c) {j : ℕ} (hr : r∈R) (l : bad G p r c j) :
    ∃ e u, u∈R ∧ G.Adj e u ∧ G.Adj e (p c) ∧ ∀ i, i<c → ¬near G e (p i) := by
  by_contra no
  let q := p
  have cl : HolePacking.sealed G (safe G q (c-1)) R := by
    intro u hu y hy uy
    apply w.closed _ hu _ _ uy
    intro i hi hit
    by_cases lt : i<c
    · exact hy i (by omega) hit
    rw [show i=c by omega] at hit
    apply no
    have edge := hit.resolve_left (fun eq => w.outside hu c le_rfl (.inr (eq ▸ uy)))
    exact ⟨y,u,hu,uy.symm,edge,fun i li => hy i (by omega)⟩
  have rm : Room G q R (c-1) := ⟨⟨w.path.walk,fun i hi => w.path.edge i (by omega),
    fun i k ik kc => w.path.far i k ik (by omega)⟩,
    fun _ hv i hi => w.outside hv i (by omega),cl⟩
  obtain ⟨x,e,k,miss⟩ := align w.path.walk le_rfl l
  have sx : x∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
  have hx := e.elim (fun eq => show x∈R from eq.symm ▸ hr)
    (fun d => cl _ hr _ sx d.symm)

  have g : gate G q (c-1) a := ⟨ga.1,fun i lo hi => ga.2 i lo (by omega)⟩
  obtain ⟨z,j,zx,sz,_,_⟩ := fromFull pc un rm.path g sx k
  have zr := zx.elim (fun eq => show z∈R from eq.symm ▸ hx)
    (fun e => cl _ hx _ (dropSafe pc sz) e.symm)
  exact sz 0 (by omega) (.inr (sees z zr).symm)

theorem keep (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (path : Path G p (c-1))
    (stb : Stable G p c R) (hu : u∈R) (hy : y∈R)
    (allx : ∀ k∈R, G.Adj x k) (sx : LongHoleStock.tail G p c x)
    (l : bad G (front u (fun i => p (i+1))) y c c)
    (w : v∈LongHolePlain.options G c p x) (uv : G.Adj u v) :
    G.Adj y v := by
  by_contra no
  obtain ⟨v1,xv,tail⟩ := w
  let q := front u (front v (fun i => p (i+1)))
  have hq : Path G q c := by
    refine ⟨frontLine uv (frontLine v1 (fun i => path.walk (i+1))),?_,?_⟩
    · rintro (_|(_|i)) hi
      · exact uv
      · exact v1
      exact path.edge (i+1) (by omega)
    rintro (_|(_|i)) (_|(_|j)) lo hi <;> try omega
    · exact stb.clear hu (j+1) (by omega)
    · exact tail (j+1) (by omega) (by omega)
    exact path.far (i+1) (j+1) (by omega) (by omega)
  have yv : ¬near G y v :=
    fun t => no (t.resolve_left (fun e => stb.clear hy 1 (by omega) (.inr (e.symm ▸ v1))))
  have yu : ¬near G y u := by
    intro e
    apply l
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    change near G y (front u (fun i => p (i+1)) (pos c 0))
    rw [pos,if_pos (by omega)]
    exact e
  have sy : y∈safe G q c := by
    rintro (_|(_|i)) hi
    · exact yu
    · exact yv
    exact stb.clear hy (i+1) (by omega)
  have ly : bad G q y c 1 := by
    have eq : LongHoleRoom.roster c 1 q =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      rw [LongHoleRoom.roster,LongHoleRoom.roster,pos,pos,if_pos i.isLt]
      rcases i with ⟨_|i,hi⟩
      · rfl
      rw [if_neg (by dsimp;omega)]
      rfl
    rwa [bad,eq]
  have gx : gate G q c x := by
    refine ⟨allx _ hu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xv
    exact sx (i+1) (by omega) (by omega)
  have step (i) (lo : 1 ≤ i) (_hi : i<c) : q (i+1)=p i := by
    cases i with
    | zero => omega
    | succ i => rfl
  have xy := allx y hy
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region sy G
  have keep : HolePacking.sealed G (safe G q c) R := by
    intro s hs t ht adj
    refine stb.step hs hu (.inr adj.symm) (fun e => ht 0 (by omega) (.inr e)) ?_
    intro i lo hi
    rw [← step i lo (by omega)]
    exact ht (i+1) (by omega)
  have tr := LongHoleSquare.sealSubset keep sub conn yt hy
  have tq : Room G q T c := ⟨hq,sub,cl⟩
  obtain ⟨z,t,ht,zt,zc,miss⟩ := LongHoleFree.rear pc un gx (fun i hi => allx i (tr hi)) tq yt ly
  have xz := LongHoleRoom.cross pc hh hq gx yt xy sub conn ht zt.symm zc miss
  have hz : Rim G c (sites q x z c) q x z :=
    ⟨hq,gx,zc,miss,xz,fun _ => Iff.rfl⟩
  have zy := (LongHolePlain.fill pc np hz sy xy).symm
  exact LongHoleStock.exclude pc hh un np stb hu hy allx hz step rfl sy zy ly

end LongHoleFree

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleStock
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_growth_without_minimality {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {A : Set V} {a b : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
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
  have atail : LongHoleStock.tail G p c a := (LongHoleShared.entrance pc (cycle u au)).2
  have aout : a∉A := fun ha => (aa a ha).ne rfl
  have sub : M u ⊆ M y := by
    rintro n ⟨e,n1,rest⟩
    obtain ⟨w,⟨out,tw,z,hz,zw⟩,miss⟩ :=
      LongHoleFree.witness pc un aa atail aout path ay ly e n1 rest
    have ww (k) (ak : k∈A) : G.Adj w k := by
      by_contra neg
      exact out (sealed k ak hz zw neg tw)
    exact ⟨LongHoleFree.keep pc hh un np path stb au ay ww tw ly ⟨n1,miss,rest⟩ e,n1,rest⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))
  obtain ⟨n,yn,nu,n1,rest⟩ := LongHoleStock.increase pc np (cycle u au) stb au ay
    (cycle y ay).link (fun k hk => (aa k hk).symm) ly
  have hm : n∈M y := ⟨yn,n1,rest⟩
  rw [← eq] at hm
  exact nu (.inr hm.1.symm)

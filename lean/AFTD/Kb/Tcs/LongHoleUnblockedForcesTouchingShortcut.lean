import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_forces_touching_shortcut

Topic: graphs   Node: d08341038ade

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Assume c at least three, a finite graph without holes longer than c+3, without vertices outside an induced (c+3)-cycle seeing exactly one of its sites and without a stopped full line. Take a connected minimum full losing region S off a path of c sites with a full losing robber inside and a private entrance at the first site touching S. In a proper connected subregion R of S minimal for an endpoint loss off a path q on sites zero to c, we can choose a full loser u on the first c sites and vertices d,e closing q to an induced (c+3)-cycle, both adjacent to u. The path d,q(0),...,q(c−1) closes through u,b with b missing e and seeing q(c). Some x in R misses both d and e and sees u,b. There are k in R seeing d,b,x and a vertex z seeing exactly the endpoints among the sites of q. It misses k, sees d or b, and touches R.
-/

namespace LongHoleStock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S R H A : Set V} {a b d x u v z : V}
set_option maxHeartbeats 1800000

omit [Fintype V] in
theorem escape (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p R c) (conn : (G.induce R).Connected)
    (f : Rim G c H p a d) (hu : u∈R) (ua : G.Adj u a)
    (hx : x∈R) (xz : G.Adj x z) (out : z∉R)
    (zu : ¬G.Adj z u) (rest : LongHoleStock.tail G p c z) :
    shortcut G p c z := by
  have du := (LongHolePlain.fill pc np f (rm.outside hu) ua.symm).symm
  have edge (i) (hi : i≤c) (hit : near G z (p i)) : G.Adj z (p i) :=
    hit.resolve_left (fun eq => rm.outside hx i hi (.inr (eq ▸ xz)))
  have zc : G.Adj z (p c) := by
    by_contra no
    have miss : ¬near G z (p c) := fun hit => no (edge _ le_rfl hit)
    have later (i) (lo : 1 ≤ i) (hi : i≤c) : ¬near G z (p i) := by
      rcases hi.lt_or_eq with lt|rfl
      · exact rest i lo (by omega)
      exact miss
    have z0 : G.Adj z (p 0) := by
      by_contra neg
      apply out
      apply rm.closed _ hx _ _ xz
      intro i hi
      by_cases h : i=0
      · subst i
        exact fun e => neg (edge 0 hi e)
      exact later i (by omega) hi
    have gz : gate G p c z := ⟨z0,later⟩
    have zd := LongHoleRoom.cross pc hh rm.path gz hx xz.symm rm.outside conn hu du.symm f.last f.miss
    have h : Rim G c (sites p z d c) p z d := ⟨rm.path,gz,f.last,f.miss,zd,fun _ => Iff.rfl⟩
    exact zu (LongHolePlain.fill pc np h.reverse ((reverseRoom rm).outside hu) du).symm
  refine ⟨?_,zc,rest⟩
  by_contra no
  have off (i) (hi : i<c) : ¬near G z (p i) := by
    by_cases h : i=0
    · subst i
      exact fun e => no (edge 0 hi.le e)
    exact rest i (by omega) (by omega)
  have az := LongHoleRoom.cross pc hh rm.path f.first hu ua.symm rm.outside conn hx xz zc off
  have h : Rim G c (sites p a z c) p a z := ⟨rm.path,f.first,zc,off,az,fun _ => Iff.rfl⟩
  exact zu (LongHolePlain.fill pc np h (rm.outside hu) ua.symm).symm

def centers (G : SimpleGraph V) (R : Set V) (a b : V) : Set V :=
  {k | k∈R ∧ G.Adj k a ∧ G.Adj k b}

omit [Fintype V] in
theorem stable (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (rm : Room G p R c)
    (cycle : ∀ k∈centers G R a b, Rim G c (sites (front a p) k b c) (front a p) k b)
    (keep : ∀ u∈centers G R a b, ∀ ⦃s t⦄, s∈R → G.Adj s t → ¬G.Adj t u →
      LongHoleStock.tail G p c t → t∈R) :
    Stable G p c (centers G R a b) := by
  refine ⟨fun _ e i hi => rm.outside e.1 i (by omega),?_⟩
  intro i j k hi hj ki kj rest
  have kr : k∈R := ki.elim (fun eq => eq.symm ▸ hi.1)
    (fun e => keep j hj hi.1 e.symm kj rest)
  have ka : G.Adj k a := by
    by_contra no
    have s : k∈safe G (front a p) c := by
      rintro (_|n) hn
      · exact fun e => no (e.resolve_left (fun eq => rm.outside kr 0 (by omega)
          (.inr (eq.symm ▸ (cycle i hi).path.edge 0 (by omega)))))
      exact rm.outside kr n (by omega)
    have kb := LongHolePlain.fill pc np (cycle i hi) s
      (ki.resolve_left (fun eq => no (eq.symm ▸ hi.2.1))).symm
    exact kj (LongHolePlain.fill pc np (cycle j hj).reverse (fun n _ => s (c-n) (by omega)) kb.symm)
  refine ⟨kr,ka,?_⟩
  by_contra no
  exact kj (LongHolePlain.pull pc np (cycle j hj) (fun i hi => rm.outside kr i (by omega)) ka
    (fun e => no (e.resolve_left (fun eq => kj (eq.symm ▸ hj.2.2.symm)))))

omit [Fintype V] [DecidableRel G.Adj] in
theorem secondSite (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H (front a p) u b) (sc : shortcut G p c z)
    (zu : ¬near G z u) : G.Adj z a ∨ G.Adj z b := by
  obtain ⟨r,hr,ne,e⟩ := LongHolePlain.second pc np h (p 0)
    ((h.sites _).mpr (.inr (.inr ⟨1,by omega,rfl⟩))) sc.1
  rcases (h.sites r).mp hr with rfl|rfl|⟨_|i,hi,rfl⟩
  · exact (zu (.inr e)).elim
  · exact .inr e
  · exact .inl e
  by_cases zero : i=0
  · exact (ne (show p i = p 0 by rw [zero])).elim
  exact (sc.2.2 i (by omega) (by omega) (.inr e)).elim

end LongHoleStock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_forces_touching_shortcut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r t : V}
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (ht : t∈S) (at' : G.Adj a t) (cs : (G.induce S).Connected) :
    ∃ (R : Set V) (q : ℕ → V) (d e u b x k z : V),
      R ⊆ S ∧ R ≠ S ∧ (G.induce R).Connected ∧ LongHoleEnd.minimal G c R ∧
      LongHoleRoom.Room G q R c ∧ u∈R ∧ LongHoleRoom.bad G q u c c ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q d e c) q d e ∧ G.Adj u d ∧ G.Adj u e ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front d q) u b c)
        (LongHolePair.front d q) u b ∧ ¬LongHoleTrace.near G e b ∧
      x∈R ∧ ¬LongHoleTrace.near G x d ∧ G.Adj x u ∧ G.Adj x b ∧
      G.Adj b (q c) ∧ ¬LongHoleTrace.near G x e ∧
      k∈R ∧ G.Adj k d ∧ G.Adj k b ∧ G.Adj x k ∧ LongHoleStock.shortcut G q c z ∧
      ¬LongHoleTrace.near G z k ∧ (G.Adj z d ∨ G.Adj z b) ∧
      (∃ s∈R, G.Adj s z) := by
  obtain ⟨R,rs,pr,⟨conn,q,w,u,hu,lu⟩,sm⟩ :=
    long_hole_unblocked_full_region_has_endpoint G c pc hh un np bs cs rm hr l ga ht at'
  obtain ⟨e,x,hx,ex,ec,off⟩ := LongHoleEnd.rear pc bs rs pr w hu lu
  obtain ⟨d,v,hv,dv,d0,rest⟩ := LongHoleEnd.rear pc bs rs pr (reverseRoom w) hu
    (reverseBad lu (le_refl c))
  have gd : gate G q c d := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using d0,?_⟩
    intro i lo hi
    have h := rest (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  have de := LongHoleRoom.cross pc hh w.path gd hv dv w.outside conn hx ex.symm ec off
  have f : Rim G c (sites q d e c) q d e :=
    ⟨w.path,gd,ec,off,de,fun _ => Iff.rfl⟩
  have hits := LongHoleEnd.both pc hh np sm w f hv dv f hu lu
  have du := hits.1
  have eu := hits.2
  obtain ⟨b,x,h,eb,hx,xd,xu,xb,⟨j,pj,_,lx⟩,attack⟩ :=
    long_hole_unblocked_minimum_endpoint_attack pc hh un np sm w conn f hu du.symm lu
  have xe : ¬near G x e := by
    rintro (eq|edge)
    · exact w.outside hx c le_rfl (.inr (eq.symm ▸ f.last))
    exact xd (.inr (LongHolePlain.fill pc np f.reverse ((reverseRoom w).outside hx) edge.symm))
  have bq : G.Adj b (q c) := by
    have sb : b∈safe G (front e (front d q)) c := by
      rintro (_|i) hi
      · exact fun hit => eb (flip hit)
      exact h.miss i (by omega)
    have f' := (f.shift pc).shift pc
    exact LongHolePlain.fill pc np f'.reverse (fun i _ => sb (c-i) (by omega)) h.last.symm
  let A := centers G R d b
  have ar : A ⊆ R := fun _ hk => hk.1
  have cycle (k) (hk : k∈A) := LongHoleUp.center h
    (fun i hi => w.outside hk.1 i (by omega)) hk.2.1 hk.2.2
  have ne : A.Nonempty := ⟨u,hu,du.symm,h.link⟩
  have path : Path G q (c-1) := ⟨w.path.walk,fun i hi => w.path.edge i (by omega),
    fun i k ik kc => w.path.far i k ik (by omega)⟩
  have gd : gate G q (c-1) d := ⟨f.first.1,fun i lo hi => f.first.2 i lo (by omega)⟩
  have lost : ∃ k∈A, ∃ z∈LongHoleStock.exits G q c R, ¬G.Adj z k := by
    by_contra! seen
    have keep : ∀ k∈A, ∀ ⦃s z⦄, s∈R → G.Adj s z → ¬G.Adj z k →
        LongHoleStock.tail G q c z → z∈R := by
      intro k ak s z hs sz zk tail
      by_contra out
      exact zk (seen k ak z ⟨out,tail,s,hs,sz⟩)
    have stb := LongHoleStock.stable pc np w cycle keep
    have reply (k) (ak : k∈A) : ∃ y∈A, bad G (front k (fun i => q (i+1))) y c c := by
      obtain ⟨y,yx,yk,rest,ly,yin⟩ := attack k ak.1 ak.2.1 ak.2.2
      have yr := keep k ak hx yx.symm (fun e => yk (.inr e)) rest
      exact ⟨y,⟨yr,yin yr⟩,ly⟩
    obtain ⟨k,ak,z,hz,zk⟩ :=
      long_hole_unblocked_growth_forces_exit pc hh un np bs rs ar path gd
        (fun _ hr i hi => w.outside hr i (by omega)) stb ne cycle hx pj lx reply
    exact zk (seen k ak z hz)
  obtain ⟨k,ak,z,⟨out,rest,s,hs,sz⟩,zk⟩ := lost
  have sc := LongHoleStock.escape pc hh np w conn f ak.1 ak.2.1 hs sz out zk rest
  have zn : ¬near G z k := fun e => zk (e.resolve_left (fun eq => out (eq.symm ▸ ak.1)))
  have sx : x∈safe G (front d q) c := by
    rintro (_|i) hi
    · exact xd
    exact w.outside hx i (by omega)
  have xk := LongHolePlain.fill pc np (cycle k ak).reverse (fun i _ => sx (c-i) (by omega)) xb.symm
  exact ⟨R,q,d,e,u,b,x,k,z,rs,pr,conn,sm,w,hu,lu,f,du.symm,eu.symm,h,eb,hx,xd,xu,xb,bq,xe,
    ak.1,ak.2.1,ak.2.2,xk,sc,zn,LongHoleStock.secondSite pc np (cycle k ak) sc zn,s,hs,sz⟩

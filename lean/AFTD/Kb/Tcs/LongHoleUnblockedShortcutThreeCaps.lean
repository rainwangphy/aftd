import AFTD.Prelude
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge

/-!
# long_hole_unblocked_shortcut_three_caps

Topic: graphs   Node: da1472602658

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Take c at least three, a finite simple graph with no hole longer than c+3, no outside vertex with exactly one neighbor on an induced (c+3)-cycle and no stopped full line. Fix an induced path P of c sites and a minimum full losing region S off its closed neighborhood, with a loss in S against all of P and a private entrance at the first site touching S. There are two induced (c+3)-cycles in orders d,q(0),...,q(c),e and k,q(0),...,q(c),b, with edges dk and eb and nonedges db and ke. A vertex x of degree at least c+2 lies outside the closed neighborhood of the first cycle and sees k,b and a vertex v outside that cycle whose only neighbors on it are q(i),q(i+1) for some 0<i<i+1<c. A vertex z sees q(1) and e, is neither equal nor adjacent to any of k,q(2),...,q(c), and sees at least one of q(0) and b. It has a neighbor s that is neither equal nor adjacent to any of q(1),...,q(c),e. Moreover k,x,s all belong to S.
-/

namespace LongHoleRung
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShadow
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c j : ℕ} {p q : ℕ → V} {S R T H : Set V} {x y u v a b r z : V}
set_option maxHeartbeats 2300000

theorem stop (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c)
    (sm : LongHoleEnd.minimal G c R)
    (tr : T ⊆ R) (pr : T ≠ R) (room : Room G p T c) (ct : (G.induce T).Connected)
    (h : Rim G c H p a b) (xt : x∈T) (ax : G.Adj a x) :
    block G p c a x := by
  intro i hi y yx sy l
  have yt := LongHoleCircuit.confine pc hh h room ct xt ax x xt y sy yx.symm
  obtain ⟨s,hs,_,k⟩ := (long_hole_unblocked_shift_alignment G c pc hh un np
    room ct h.first xt ax).2 y yt sy i hi l
  exact pr (Set.Subset.antisymm tr (sm T tr ⟨ct,p,room,s,hs,k⟩))

theorem third (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (sm : LongHoleEnd.minimal G c R)
    (h : Rim G c (sites p a b c) p a b)
    (keep : HolePacking.sealed G {x | ∀ v∈sites p a b c, ¬near G x v} R)
    (touch : ∃ r∈R, ∃ v∈sites p a b c, near G r v)
    (xr : x∈R) (out : ∀ v∈sites p a b c, ¬near G x v)
    (jc : j≤c) (l : bad G p x c j) :
    ∃ y d, G.Adj x y ∧ G.Adj (p j) d ∧ d∈sites p a b c ∧
      ∀ v∈sites p a b c, y≠v ∧ (G.Adj y v ↔ v=p j ∨ v=d) := by
  have path : Path G (front a p) (c+1) := by
    rcases h.path.push h.first.1 (by omega : 0<c) h.first.2 with t|⟨i,lo,hi,_⟩
    · exact t
    omega
  have miss (i) (lo : 1 ≤ i) (hi : i<c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact h.miss i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from h.link.symm)
    (by omega : 2≤c+1) le_rfl h.last miss
  have ran : Set.range f = sites p a b c := by
    ext v
    rw [h.sites]
    constructor
    · rintro ⟨i,rfl⟩
      rw [hf]
      obtain ⟨_|(_|k),hi⟩ := i
      · exact .inr (.inl rfl)
      · exact .inl rfl
      exact .inr (.inr ⟨k,by omega,rfl⟩)
    rintro (rfl|rfl|⟨k,hk,rfl⟩)
    · exact ⟨⟨1,by omega⟩,hf _⟩
    · exact ⟨⟨0,by omega⟩,hf _⟩
    exact ⟨⟨k+2,by omega⟩,hf _⟩
  let s (i : Fin c) : Fin (c+3) := ⟨pos j i.val+2,by unfold pos; split <;> omega⟩
  have hs : Function.Injective s := by
    intro i k eq
    have e := congrArg Fin.val eq
    dsimp only [s,pos] at e
    apply Fin.ext
    split_ifs at e <;> omega
  have loss : ¬CopsCanWinFrom G c (fun i => f (s i)) x := by
    have eq : (fun i => f (s i)) = LongHoleRoom.roster c j p := by
      funext i
      exact hf (s i)
    rw [eq]
    exact l
  let k : Fin (c+3) := ⟨j+2,by omega⟩
  have off : k∉Set.range s := by
    rintro ⟨i,eq⟩
    have e := congrArg Fin.val eq
    dsimp only [s,pos,k] at e
    split_ifs at e <;> omega
  let F := Op606Rotation.turn f k
  let q := fun i => s i - k
  have hq : Function.Injective q := by
    intro i t eq
    apply hs
    have r' := congrArg (fun v => v+k) eq
    simpa only [q,sub_add_cancel] using r'
  have oq (i) : q i ≠ 0 := fun eq => off ⟨i,sub_eq_zero.mp eq⟩
  have loss' : ¬CopsCanWinFrom G c (fun i => F (q i)) x := by
    change ¬CopsCanWinFrom G c (fun i => f (s i-k+k)) x
    simpa only [sub_add_cancel] using loss
  obtain ⟨y,xy,ly⟩ := LongHoleTriple.lineUp pc F q hq oq loss'
  have rim := frame pc F
  have ran' : Set.range F=Set.range f := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+k,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i-k,by change f (i-k+k)=f i; rw [sub_add_cancel]⟩
  rw [ran',ran] at rim
  have hit : ¬∀ v∈sites p a b c, ¬near G y v := by
    intro away
    have yr : y∈R := xy.elim (fun eq => eq ▸ xr) (fun e => keep _ xr _ away e)
    obtain ⟨v,hv,seen⟩ := LongHoleEnd.contact pc hh np sm rim ly keep touch yr
    exact away _ hv seen
  obtain ⟨edge,yb,side⟩ := LongHoleShadow.blankCap pc np rim ly xy out hit
  have F0 : F 0 = p j := by
    change f (0+k) = p j
    rw [zero_add]
    exact hf k
  rcases side with ⟨yd,ye⟩|⟨yd,ye⟩
  · have pair := LongHoleShadow.capPair rim out edge ly yb (.inl ⟨rfl,rfl⟩) yd ye
    rw [F0] at pair
    exact ⟨y,_,edge,pair⟩
  have pair := LongHoleShadow.capPair rim out edge ly yb (.inr ⟨rfl,rfl⟩) yd ye
  rw [F0] at pair
  exact ⟨y,_,edge,pair⟩

end LongHoleRung

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 3100000

theorem long_hole_unblocked_shortcut_three_caps {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r t : V}
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (ht : t∈S) (at' : G.Adj a t) (cs : (G.induce S).Connected) :
    ∃ (q : ℕ → V) (d e k b x z s v : V) (i : ℕ),
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q d e c) q d e ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q k b c) q k b ∧
      G.Adj d k ∧ G.Adj e b ∧ ¬G.Adj d b ∧ ¬G.Adj k e ∧
      k∈S ∧ x∈S ∧ s∈S ∧ c+2 ≤ G.degree x ∧
      x∈LongHoleRoom.safe G q c ∧ ¬LongHoleTrace.near G x d ∧ ¬LongHoleTrace.near G x e ∧
      G.Adj k x ∧ G.Adj b x ∧ G.Adj x v ∧ 0 < i ∧ i+1<c ∧
      (∀ w∈LongHoleRigid.sites q d e c, v≠w ∧ (G.Adj v w ↔ w=q i ∨ w=q (i+1))) ∧
      G.Adj z (q 1) ∧ G.Adj z e ∧ (∀ j, 2≤j → j≤c → ¬LongHoleTrace.near G z (q j)) ∧
      ¬LongHoleTrace.near G z k ∧ (G.Adj z (q 0) ∨ G.Adj z b) ∧
      G.Adj s z ∧ (∀ j, 1 ≤ j → j≤c → ¬LongHoleTrace.near G s (q j)) ∧
      ¬LongHoleTrace.near G s e := by
  obtain ⟨R,q,d,e,u,_,_,_,_,rs,_,conn,sm,w,hu,lu,f,ud,_,_⟩ :=
    long_hole_unblocked_forces_touching_shortcut G c pc hh un np bs rm hr l ga ht at' cs
  obtain ⟨b,x,h,eb,hx,xd,xu,xb,⟨j,pj,jc,lx⟩,attack⟩ :=
    long_hole_unblocked_minimum_endpoint_attack pc hh un np sm w conn f hu ud lu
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
  have ne : A.Nonempty := ⟨u,hu,ud,h.link⟩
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
  let g := front d q
  let K := sites g e (q c) c
  have hk := cycle k ak
  have r : Rim G c K g e (q c) := by
    have h' := f.shift pc
    exact ⟨h'.path,h'.first,h'.last,h'.miss,h'.link,fun _ => Iff.rfl⟩
  obtain ⟨T,xt,sub,cl,ct⟩ := HolePacking.region sx G
  have tr := LongHoleSquare.sealSubset (LongHoleCircuit.confine pc hh f w conn hu ud.symm)
    sub ct xt hx
  have pr : T ≠ R := fun eq => sub (show k∈T from eq.symm ▸ ak.1) 0 (by omega) (.inr ak.2.1)
  have room : Room G g T c := ⟨hk.path,sub,cl⟩
  have lt : j<c := by
    rcases jc.lt_or_eq with l|eq
    · exact l
    rw [eq] at lx
    exact (pr (Set.Subset.antisymm tr (sm T tr ⟨ct,g,room,x,xt,lx⟩))).elim
  have bl := LongHoleRung.stop pc hh np un sm tr pr room ct hk xt xk.symm
  have br := LongHoleRung.stop pc hh np un sm tr pr (reverseRoom room) ct hk.reverse xt xb.symm
  have deg := twoHigh pc room hk.first xk.symm hk.reverse.first xb.symm xt hk.link lx lt bl br pj
  have keep : HolePacking.sealed G {r | ∀ v∈K, ¬near G r v} R := by
    intro r' hr' z' hz' adj
    apply w.closed _ hr' _ _ adj
    intro i hi
    rcases hi.lt_or_eq with li|eq
    · exact hz' _ ((r.sites _).mpr (.inr (.inr ⟨i+1,li,rfl⟩)))
    exact hz' _ ((r.sites _).mpr (.inr (.inl (congrArg q eq))))
  have touch : ∃ v∈R, ∃ m∈K, near G v m :=
    ⟨k,ak.1,d,(r.sites _).mpr (.inr (.inr ⟨0,by omega,rfl⟩)),.inr ak.2.1⟩
  have outX (v) (hv : v∈K) : ¬near G x v := by
    rcases (r.sites v).mp hv with rfl|eq|⟨i,hi,rfl⟩
    · exact xe
    · exact eq.symm ▸ w.outside hx c le_rfl
    exact sx i hi
  obtain ⟨v,m,xv,pd,dh,hit⟩ := LongHoleRung.third pc hh np sm r keep touch hx outX jc lx
  have ek := (LongHolePlain.fill pc np f (w.outside ak.1) ak.2.1.symm).symm
  have kq : ¬G.Adj k (q c) := fun e' => w.outside ak.1 c le_rfl (.inr e')
  have xq := w.outside hx c le_rfl
  obtain ⟨i,lo,hi,ends⟩ := LongHoleShadow.inside pc hh r hk ek bq.symm
    (fun ed => eb (.inr ed)) kq sx xe xq xk.symm xb.symm pj lt xv pd dh hit
  refine ⟨g,e,q c,k,b,x,z,s,v,i,r,hk,ek,bq.symm,fun ed => eb (.inr ed),kq,rs ak.1,rs hx,
    rs hs,deg.1,sx,xe,xq,xk.symm,xb.symm,xv,lo,hi,ends,sc.1,sc.2.1,?_,zn,
    LongHoleStock.secondSite pc np hk sc zn,sz,?_,w.outside hs c le_rfl⟩
  · rintro (_|j) lo' hi'
    · omega
    exact sc.2.2 j (by omega) (by omega)
  rintro (_|j) lo' hi'
  · omega
  exact w.outside hs j (by omega)

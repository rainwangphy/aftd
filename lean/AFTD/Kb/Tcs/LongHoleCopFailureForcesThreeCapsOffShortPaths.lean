import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesAvoidedHole
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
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
# long_hole_cop_failure_forces_three_caps_off_short_paths

Topic: graphs   Node: 3416349636e8

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/pdf/2001.00477#page=3 at cutoffs at least seven. Strengthens long_hole_cop_failure_forces_fan_pan_or_prism using the OP-606 pursuit and the missed-hole descent.

Let c be at least three. In a finite connected simple graph with no induced cycle of length at least c+4, suppose c cops have no winning strategy. At least one of the following holds. There is an induced path with sites 0 through c+1, site 0 of degree at least c+2, and for each j from 2 to c+1 an outside vertex seeing precisely 0 and j on the path. Or there is a pendant on an induced cycle of length c+3. Or for every induced path on at most c vertices there is a vertex x of degree at least c+2 outside its closed neighborhood with the following configuration. A hole in cyclic order d,q(0),...,q(c),e misses the closed neighborhood of x. Three neighbors y,z,t of x outside this hole see respectively just d and q(0), just e and q(c), and just q(i) and q(i+1) for some i strictly between zero and c minus one. The vertices y,z are adjacent, so they also close q into a hole of length c+3. No disjointness is required between the given short path and the hole.
-/

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c j : ℕ} {p : ℕ → V} {S T H : Set V} {a b x : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem capPair {y d e : V} (h : Rim G c H p a b) (clear : ∀ v∈H, ¬near G x v)
    (xy : G.Adj x y) (ly : bad G p y c c) (yb : G.Adj y b)
    (side : (d = a ∧ e = p c) ∨ (d = p c ∧ e = a))
    (yd : G.Adj y d) (ye : ¬near G y e) :
    G.Adj b d ∧ d∈H ∧ ∀ v∈H, y≠v ∧ (G.Adj y v ↔ v=b ∨ v=d) := by
  have ends : G.Adj b d ∧ d∈H ∧ (a=d ∨ a=e) ∧ (p c=d ∨ p c=e) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.link.symm,(h.sites _).mpr (.inl rfl),.inl rfl,.inr rfl⟩
    exact ⟨h.last,(h.sites _).mpr (.inr (.inr ⟨c,le_rfl,rfl⟩)),.inr rfl,.inl rfl⟩
  obtain ⟨bd,dh,sa,sc⟩ := ends
  refine ⟨bd,dh,?_⟩
  intro v hv
  refine ⟨fun eq => clear v hv (.inr (eq ▸ xy)),?_,?_⟩
  · intro yv
    have tip (s : v=d ∨ v=e) : v=b ∨ v=d :=
      .inr (s.resolve_right (fun eq => ye (.inr (eq ▸ yv))))
    rcases (h.sites v).mp hv with eq|eq|⟨i,hi,eq⟩
    · exact tip (eq.symm ▸ sa)
    · exact .inl eq
    rcases lt_or_eq_of_le hi with lt|last
    · exfalso
      apply ly
      refine Op606Rotation.covered_win ⟨⟨i,lt⟩,flip ?_⟩
      have edge : G.Adj y (p i) := eq ▸ yv
      simpa only [LongHoleRoom.roster,pos,if_pos lt] using (show near G y (p i) from .inr edge)
    subst i
    exact tip (eq.symm ▸ sc)
  rintro (rfl|rfl)
  · exact yb
  exact yd

theorem third (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c)
    (bs : base G c S) (sm : LongHoleShadow.Min G c S T)
    (w : Deep G c S T p a b) (xt : x∈T) (jc : j≤c) (l : bad G p x c j) :
    ∃ y d, G.Adj x y ∧ G.Adj (p j) d ∧ d∈sites p a b c ∧
      ∀ v∈sites p a b c, y≠v ∧ (G.Adj y v ↔ v=p j ∨ v=d) := by
  have h := w.rim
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
  obtain ⟨edge,yb,d,e,side,yd,ye,_⟩ := capSite pc hh np un bs sm rim w.clear w.keep
    w.conn w.proper w.sub xt xy ly
  have F0 : F 0 = p j := by
    change f (0+k) = p j
    rw [zero_add]
    exact hf k
  have pair := capPair rim (w.clear x xt) edge ly yb side yd ye
  rw [F0] at pair
  exact ⟨y,d,edge,pair⟩

end LongHoleShadow

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c j : ℕ} {p : ℕ → V} {H K : Set V} {a b u v x y d : V}
set_option maxHeartbeats 1500000

omit [DecidableRel G.Adj] in
theorem noLastCap (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Rim G c H p a b) (k : Rim G c K p u v)
    (bv : G.Adj b v) (na : ¬G.Adj a v) (sx : x∈safe G p c)
    (xa : ¬near G x a) (vx : G.Adj v x) (xy : G.Adj x y)
    (hit : ∀ t∈H, y≠t ∧ (G.Adj y t ↔ t=p (c-1) ∨ t=p c)) : False := by
  have sh := h.shift pc
  have last : front a p c = p (c-1) :=
    congrArg (front a p) (show c=c-1+1 by omega)
  have sv : v∈safe G (front a p) c := by
    rintro (_|i) hi
    · change ¬near G v a
      rintro (eq|e)
      · exact xa (.inr (eq ▸ vx.symm))
      exact na e.symm
    exact k.miss i (by omega)
  have sx' : x∈safe G (front a p) c := by
    rintro (_|i) hi
    · exact xa
    exact sx i (by omega)
  obtain ⟨T,hv,sub,cl,conn⟩ := HolePacking.region sv G
  have hx := cl _ hv _ sx' vx
  have hp (i : ℕ) (hi : i≤c) := (sh.sites (front a p i)).mpr (.inr (.inr ⟨i,hi,rfl⟩))
  have yc := (hit _ (hp c le_rfl)).2.mpr (.inl last)
  have off (i : ℕ) (hi : i<c) : ¬near G y (front a p i) := by
    obtain ⟨ne,e⟩ := hit _ (hp i hi.le)
    intro nearSite
    rcases e.mp (nearSite.resolve_left ne) with eq|eq
    · rw [← last] at eq
      by_cases next : i+1=c
      · exact (sh.path.edge i hi).ne (by rw [next]; exact eq)
      exact sh.path.far i c (by omega) le_rfl (.inl eq)
    exact sh.miss i hi (.inl eq.symm)
  have byEdge := LongHoleRoom.cross pc hh sh.path sh.first hv bv sub conn hx xy yc off
  rcases (hit b ((h.sites b).mpr (.inr (.inl rfl)))).2.mp byEdge.symm with eq|eq
  · exact h.miss (c-1) (by omega) (.inl eq)
  exact h.last.ne eq

omit [DecidableRel G.Adj] in
theorem inside (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Rim G c H p a b) (k : Rim G c K p u v)
    (au : G.Adj a u) (bv : G.Adj b v) (na : ¬G.Adj a v) (nb : ¬G.Adj u b)
    (sx : x∈safe G p c) (xa : ¬near G x a) (xb : ¬near G x b)
    (ux : G.Adj u x) (vx : G.Adj v x) (lo : 0<j) (hi : j<c) (xy : G.Adj x y)
    (pd : G.Adj (p j) d) (dh : d∈H)
    (hit : ∀ t∈H, y≠t ∧ (G.Adj y t ↔ t=p j ∨ t=d)) :
    ∃ i, 0 < i ∧ i+1<c ∧ ∀ t∈H, y≠t ∧ (G.Adj y t ↔ t=p i ∨ t=p (i+1)) := by
  rcases (h.sites d).mp dh with eq|eq|⟨i,ic,rfl⟩
  · exact (h.first.2 j lo hi.le (.inr (eq ▸ pd.symm))).elim
  · exact (h.miss j hi (.inr (eq ▸ pd.symm))).elim
  rcases lt_trichotomy i j with lt|eq|gt
  · have step : j=i+1 := by
      by_contra no
      exact h.path.far i j (by omega) hi.le (.inr pd.symm)
    by_cases zero : i=0
    · subst i
      exfalso
      apply noLastCap pc hh h.reverse k.reverse au (fun bu => nb bu.symm)
        (fun t _ => sx (c-t) (by omega)) xb ux xy
      intro t ht
      rw [LongHoleRoom.back,LongHoleRoom.back,show c-(c-1)=j by omega,Nat.sub_self]
      exact hit t ht
    refine ⟨i,by omega,by omega,?_⟩
    intro t ht
    rw [← step,or_comm]
    exact hit t ht
  · exact (pd.ne (congrArg p eq.symm)).elim
  have step : i=j+1 := by
    by_contra no
    exact h.path.far j i (by omega) ic (.inr pd)
  by_cases last : i=c
  · exfalso
    apply noLastCap pc hh h k bv na sx xa vx xy
    rw [show c-1=j by omega,← last]
    exact hit
  exact ⟨j,lo,by omega,by rw [← step]; exact hit⟩

end LongHoleShadow

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2000000

theorem long_hole_cop_failure_forces_three_caps_off_short_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) :
    LongHoleShape.fan G c ∨ LongHolePan.HasPan G (c+3) ∨
    ∀ (m : ℕ) (p : ℕ → V), m<c → LongHolePair.Path G p m →
    ∃ (q : ℕ → V) (d e y z x t : V) (i : ℕ),
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q d e c) q d e ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q y z c) q y z ∧
      G.Adj d y ∧ G.Adj e z ∧ ¬G.Adj d z ∧ ¬G.Adj y e ∧
      x∈LongHoleRoom.safe G p m ∧ c+2 ≤ G.degree x ∧ x∈LongHoleRoom.safe G q c ∧
      ¬LongHoleTrace.near G x d ∧ ¬LongHoleTrace.near G x e ∧
      G.Adj y x ∧ G.Adj z x ∧ G.Adj x t ∧ 0 < i ∧ i+1<c ∧
      ∀ v∈LongHoleRigid.sites q d e c, t≠v ∧ (G.Adj t v ↔ v=q i ∨ v=q (i+1)) := by
  by_cases s : stopped G c
  · exact .inl (LongHoleShape.getFan pc s)
  by_cases np : LongHolePan.HasPan G (c+3)
  · exact .inr (.inl np)
  right
  right
  intro m p short path
  have un := s
  obtain ⟨r,l⟩ : ∃ r, ¬CopsCanWinFrom G c (LongHoleLocal.hold c m p) r := by
    by_contra! win
    exact hl ⟨_,win⟩
  have fr : r∈safe G p m := by
    intro i hi hit
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨i,by omega⟩,flip ?_⟩
    change near G r (p (min i m))
    rwa [min_eq_left hi]
  have room : Room G p (safe G p m) m := ⟨path,Set.Subset.rfl,fun _ _ _ hv _ => hv⟩
  have ex : full G c m (safe G p m) := ⟨short,p,r,room,fr,l⟩
  obtain ⟨S,T,q,d,e,sd,bs,_,w,sm⟩ :=
    long_hole_unblocked_loss_forces_avoided_hole G hc c pc hh un np m _ ex
  obtain ⟨x,hx,j,jc,k⟩ := w.loss
  obtain ⟨t,f,hf,tf,tc,off⟩ := LongHoleShadow.rear pc bs w
  obtain ⟨nj,y,yx,ye,yf,_⟩ := LongHoleShadow.exitAt pc hh np un bs w.reverse sm
    (endGate tc off) hf tf hx (reverseBad k jc)
  have gy : gate G q c y := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using ye,?_⟩
    intro i lo hi
    have h := yf (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  obtain ⟨lt,z,zx,ze,zf,_⟩ := LongHoleShadow.exitAt pc hh np un bs w sm gy hx yx hx k
  have gz := endGate ze zf
  have yz := LongHoleRoom.cross pc hh w.room.path gy hx yx w.room.outside w.conn hx zx.symm ze zf
  have bl := LongHoleShadow.stop pc hh np bs w sm gy hx yx hx
  have rr := LongHoleShadow.stop pc hh np bs w.reverse sm gz hx zx hx
  have large := twoHigh pc w.room gy yx gz zx hx yz k (by omega) bl rr (by omega)
  have h := w.rim
  obtain ⟨xd,xe⟩ := w.away x hx
  have sx := w.room.outside hx
  have miss : ¬G.Adj y e := by
    intro ed
    have alt : Rim G c (sites q y e c) q y e :=
      ⟨h.path,gy,h.last,h.miss,ed,fun _ => Iff.rfl⟩
    exact xe (.inr (LongHolePlain.fill pc np alt sx yx))
  have miss' : ¬G.Adj d z := by
    intro ed
    have alt : Rim G c (sites q d z c) q d z :=
      ⟨h.path,h.first,ze,zf,ed,fun _ => Iff.rfl⟩
    exact xd (.inr (LongHolePlain.fill pc np alt.reverse (w.reverse.room.outside hx) zx))
  have dy := LongHolePlain.headLink pc np h gy miss
  have ez := LongHolePlain.headLink pc np h.reverse gz (fun ed => miss' ed.symm)

  have other : Rim G c (sites q y z c) q y z :=
    ⟨h.path,gy,ze,zf,yz,fun _ => Iff.rfl⟩
  obtain ⟨t,r',xt,pd,dh,hit⟩ := LongHoleShadow.third pc hh np un bs sm w hx jc k
  obtain ⟨i,lo,hi,ends⟩ := LongHoleShadow.inside pc hh h other dy ez miss' miss sx
    xd xe yx zx (by omega : 0 < j) (by omega : j < c) xt pd dh hit
  exact ⟨q,d,e,y,z,x,t,i,h,other,dy,ez,miss',miss,sd (w.sub hx),large.1,sx,
    xd,xe,yx,zx,xt,lo,hi,ends⟩

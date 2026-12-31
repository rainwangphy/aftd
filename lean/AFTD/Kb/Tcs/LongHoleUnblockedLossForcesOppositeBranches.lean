import AFTD.Prelude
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
# long_hole_unblocked_loss_forces_opposite_branches

Topic: graphs   Node: 2f855a74fe7f

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for cutoffs at least seven. Uses the induced path pursuit of OP-606 and the minimum region in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite connected graph with no induced cycle of length at least c+4, c at least three, suppose the blocked full path of long_hole_cop_failure_forces_blocked_full_path does not exist. Take a region D sealed outside the closed neighborhood of an induced path on at most c vertices, with one cop at each site and all spare cops on its last site, from which a robber in D can escape. Inside D there is a minimum full region S at a path p with c sites, a losing robber r against p, and opposite nonadjacent entrances a,b adjacent to r. The region S has two anticomplete connected subsets T and U reached in a single robber step from r. They are components outside the closed neighborhoods of the respective one-site extensions of p by a and by b. Each contains a loss against the corresponding extended path with one omission, and each contains an active robber of degree at least c+2 as in LongHoleRoom.Active. The first is minimal among all such proper branches in S. No vertex in it defeats the full deployment on p, or any gapped deployment extending p by b when the vertex avoids that whole extension.
-/

namespace LongHoleFork
open LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T U D : Set V} {c m j : ℕ} {a b r u x z : V}
set_option maxHeartbeats 1200000

def stopped (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (p : ℕ → V) (r a : V), Path G p (c-1) ∧
    gate G p (c-1) a ∧ G.Adj a r ∧ r ∈ safe G p (c-1) ∧ bad G p r c c ∧
    block G p c a r

def full (G : SimpleGraph V) (c m : ℕ) (D : Set V) : Prop :=
  m < c ∧ ∃ p r, Room G p D m ∧ r∈D ∧ quiet G c m p r

def base (G : SimpleGraph V) (c : ℕ) (S : Set V) : Prop :=
  ∀ T n, T ⊆ S → full G c n T → S.ncard ≤ T.ncard ∧ (T = S → c-1 ≤ n)

theorem shrink [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) (ex : full G c m D) :
    ∃ S p r a u, S ⊆ D ∧ base G c S ∧ (G.induce S).Connected ∧
      Room G p S (c-1) ∧ r∈S ∧ bad G p r c c ∧
      gate G p (c-1) a ∧ u∈S ∧ G.Adj a u := by
  classical
  let P (k : ℕ) := ∃ S n, S ⊆ D ∧ full G c n S ∧ Set.ncard S=k
  have hp : ∃ k, P k := ⟨_,D,m,Set.Subset.rfl,ex,rfl⟩
  let Q (n : ℕ) := ∃ S, S ⊆ D ∧ full G c n S ∧ Set.ncard S=Nat.find hp
  have hq : ∃ n, Q n := by
    obtain ⟨S,n,hs⟩ := Nat.find_spec hp
    exact ⟨n,S,hs⟩
  obtain ⟨S,sd,⟨mc,p,r,room,hr,l⟩,k⟩ := Nat.find_spec hq
  let n := Nat.find hq
  have sm (T : Set V) (i : ℕ) (ts : T ⊆ S) (e : full G c i T) :
      S.ncard ≤ T.ncard ∧ (T=S → n ≤ i) := by
    refine ⟨k.le.trans (Nat.find_min' hp ⟨T,i,ts.trans sd,e,rfl⟩),?_⟩
    rintro rfl
    exact Nat.find_min' hq ⟨_,sd,e,k⟩
  have conn : (G.induce S).Connected := by
    obtain ⟨T,rt,sub,cl,conn⟩ := HolePacking.region hr G
    have room' : Room G p T n := ⟨room.path,sub.trans room.outside,
      fun v hv z hz vz => cl v hv z (room.closed _ (sub hv) _ hz vz) vz⟩
    have eq := Set.eq_of_subset_of_ncard_le sub (sm T n sub ⟨mc,p,r,room',rt,l⟩).1
    rwa [← eq]
  have mc' : n<c := mc
  have tip : ∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p n) ∧ ∀ i, i<n → ¬near G b (p i) := by
    change Room G p S n at room
    change quiet G c n p r at l
    generalize hn : n = d at mc' room l ⊢
    cases d with
    | zero =>
      obtain ⟨b,u,h,e,v⟩ := trivialGate hc room hr
      exact ⟨b,u,h,e,v,fun i hi => by omega⟩
    | succ d =>
      by_contra no
      have ng : ¬∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p (d+1)) ∧ ∀ i, i≤d → ¬near G b (p i) :=
        fun ⟨_,_,h,e,v,k⟩ => no ⟨_,_,h,e,v,fun i hi => k i (by omega)⟩
      obtain ⟨cl,y,hy,t⟩ := dropLast room.path room.outside room.closed hr l ng
      have short : Room G p S d := ⟨⟨room.path.walk,
        fun i hi => room.path.edge _ (by omega),fun i j ij h => room.path.far i j ij (by omega)⟩,
        fun _ h i hi => room.outside h i (by omega),cl⟩
      have le := (sm S d Set.Subset.rfl ⟨by omega,p,y,short,hy,t⟩).2 rfl
      omega
  obtain ⟨a,u,hu,au,ae,off⟩ := tip
  have eq : n=c-1 := by
    by_contra h
    have lt : n+1<c := by omega
    obtain ⟨q,T,y,f,sub,small,out,cl,hy,t⟩ :=
      extendLast lt room.path room.outside room.closed hr l hu au ae off
    exact Nat.not_le_of_lt small (sm T (n+1) sub ⟨lt,q,y,⟨f,out,cl⟩,hy,t⟩).1
  change Room G p S n at room
  change quiet G c n p r at l
  rw [eq] at room l ae off
  have bad' : bad G p r c c := by
    have same : LongHoleRoom.roster c c p = hold c (c-1) p := by
      funext i
      simp only [LongHoleRoom.roster,pos,hold,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold bad
    rw [same]
    exact l
  refine ⟨S,_,r,a,u,sd,?_,conn,reverseRoom room,hr,LongHoleSquare.turn bad',endGate ae off,hu,au⟩
  intro T i ts e
  exact ⟨(sm T i ts e).1,fun z => eq.ge.trans ((sm T i ts e).2 z)⟩

theorem pushPath (pc : 3≤c) (h : Path G p (c-1)) (ga : gate G p (c-1) a) :
    Path G (front a p) c := by
  rcases h.push ga.1 (by omega : 0<c-1) ga.2 with ok|⟨i,lt,le,_⟩
  · rwa [Nat.sub_add_cancel (by omega : 1≤c)] at ok
  omega

theorem extendSafe (pc : 3≤c) (hx : x ∈ safe G p (c-1)) (no : ¬near G x a) :
    x ∈ safe G (front a p) c := by
  rintro (_|i) hi
  · exact no
  exact hx i (by omega)

theorem dropSafe (pc : 3≤c) (hx : x ∈ safe G (front a p) c) :
    x ∈ safe G p (c-1) := fun i hi => hx (i+1) (by omega)

theorem fromFull (pc : 3≤c) (un : ¬stopped G c)
    (h : Path G p (c-1)) (ga : gate G p (c-1) a) (hr : r ∈ safe G p (c-1))
    (l : bad G p r c c) :
    ∃ x j, near G x r ∧ x ∈ safe G (front a p) c ∧ j≤c ∧ bad G (front a p) x c j := by
  by_cases e : near G r a
  · have ar := (e.resolve_left (fun eq => hr 0 (by omega) (.inr (eq.symm ▸ ga.1)))).symm
    have no : ¬block G p c a r := fun blk => un ⟨p,r,a,h,ga,ar,hr,l,blk⟩
    unfold block at no
    push Not at no
    obtain ⟨j,jc,x,xr,sx,k⟩ := no
    exact ⟨x,j,.inr xr,sx,jc,k⟩
  refine ⟨r,0,.inl rfl,extendSafe pc hr e,by omega,?_⟩
  have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  unfold bad
  rwa [eq]

structure Branch (G : SimpleGraph V) (c : ℕ) (S T : Set V) (p : ℕ → V) (a : V) : Prop where
  parent : Room G p S (c-1)
  door : gate G p (c-1) a
  sub : T ⊆ S
  proper : T ≠ S
  room : Room G (front a p) T c
  conn : (G.induce T).Connected
  loss : ∃ x∈T, ∃ j≤c, bad G (front a p) x c j

theorem getBranch [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (room : Room G p S (c-1))
    (ga : gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u)
    (hx : x∈S) (sx : x∈safe G (front a p) c) (jc : j≤c) (l : bad G (front a p) x c j) :
    ∃ T, x∈T ∧ Branch G c S T p a := by
  obtain ⟨T,xt,sub,cl,conn⟩ := HolePacking.region sx G
  have ts := LongHoleSquare.sealSubset room.closed
    (show T ⊆ safe G p (c-1) from fun y hy => dropSafe pc (sub hy)) conn xt hx
  refine ⟨T,xt,room,ga,ts,?_,⟨pushPath pc room.path ga,sub,cl⟩,conn,x,xt,j,jc,l⟩
  rintro rfl
  exact sub hu 0 (by omega) (.inr au.symm)

end LongHoleFork

namespace LongHoleFork
open LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T U D : Set V} {c m j : ℕ} {a b r u x z : V}
set_option maxHeartbeats 1200000

def leastBranch (G : SimpleGraph V) (c : ℕ) (S T : Set V) : Prop :=
  ∀ U q w, Branch G c S U q w → T.ncard ≤ U.ncard

theorem pick [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (un : ¬stopped G c)
    (room : Room G p S (c-1)) (hr : r∈S) (l : bad G p r c c)
    (ga : gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u) :
    ∃ T q w, Branch G c S T q w ∧ leastBranch G c S T := by
  classical
  obtain ⟨x,j,e,sx,jc,k⟩ := fromFull pc un room.path ga (room.outside hr) l
  have hx : x∈S := e.elim (fun h => h.symm ▸ hr)
    (fun d => room.closed _ hr _ (dropSafe pc sx) d.symm)
  obtain ⟨T,_,t⟩ := getBranch pc room ga hu au hx sx jc k
  let P (n : ℕ) := ∃ U q w, Branch G c S U q w ∧ Set.ncard U=n
  have ex : ∃ n, P n := ⟨_,T,p,a,t,rfl⟩
  obtain ⟨U,q,w,br,eq⟩ := Nat.find_spec ex
  exact ⟨U,q,w,br,fun W s d he => eq.le.trans (Nat.find_min' ex ⟨W,s,d,he,rfl⟩)⟩

def rearDoor (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (a b : V) : Prop :=
  G.Adj b (front a p c) ∧ ∀ i, i<c → ¬near G b (front a p i)

theorem rearDoor.gateBack [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (bq : rearDoor G c p a b) :
    gate G (LongHoleRoom.back p (c-1)) (c-1) b := by
  apply endGate
  · have e := bq.1
    rw [show c=(c-1)+1 by omega] at e
    exact e
  exact fun i hi => bq.2 (i+1) (by omega)

theorem opposite [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (bs : base G c S)
    (t : Branch G c S T p a) :
    ∃ b u, rearDoor G c p a b ∧ u∈T ∧ G.Adj b u := by
  by_contra no
  let q := front a p
  have cl : HolePacking.sealed G (safe G q (c-1)) T := by
    intro u hu y hy uy
    apply t.room.closed _ hu _ _ uy
    intro i hi hit
    by_cases lt : i<c
    · exact hy i (by omega) hit
    rw [show i=c by omega] at hit
    apply no
    have edge := hit.resolve_left (fun eq => t.room.outside hu c le_rfl (.inr (eq ▸ uy)))
    exact ⟨y,u,⟨edge,fun i li => hy i (by omega)⟩,hu,uy.symm⟩
  have rm : Room G q T (c-1) := ⟨⟨t.room.path.walk,fun i hi => t.room.path.edge i (by omega),
    fun i k ik kc => t.room.path.far i k ik (by omega)⟩,
    fun _ hv i hi => t.room.outside hv i (by omega),cl⟩
  obtain ⟨r,hr,j,jc,l⟩ := t.loss
  obtain ⟨x,e,k,miss⟩ := align t.room.path.walk le_rfl l
  have sx : x∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
  have hx := e.elim (fun eq => show x∈T from eq.symm ▸ hr)
    (fun d => cl _ hr _ sx d.symm)
  have qq : quiet G c (c-1) q x := by
    have eq : hold c (c-1) q = LongHoleRoom.roster c c q := by
      funext i
      simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  exact t.proper (Set.eq_of_subset_of_ncard_le t.sub
    (bs T (c-1) t.sub ⟨by omega,q,x,rm,hx,qq⟩).1)

theorem wall (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u)
    (hx : x∈T) (hr : r∈S) (rx : G.Adj r x) (out : r∉T) :
    G.Adj a r ∧ G.Adj b r := by
  have ar : G.Adj a r := by
    by_contra miss
    have ra : ¬near G r a := by
      rintro (eq|adj)
      · exact t.parent.outside hr 0 (by omega) (.inr (eq.symm ▸ t.door.1))
      exact miss adj.symm
    exact out (t.room.closed _ hx _ (extendSafe pc (t.parent.outside hr) ra) rx.symm)
  have gr : gate G (front a p) c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact t.parent.outside hr i (by omega)
  exact ⟨ar,(cross pc hh t.room.path gr hx rx t.room.outside t.conn hu bu.symm bq.1 bq.2).symm⟩

theorem holdBoundary (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u) :
    HolePacking.sealed G (safe G (front b (LongHoleRoom.back p (c-1))) c) T := by
  intro x hx y hy xy
  have ys := (reverseRoom t.parent).closed _ (t.sub hx) _ (dropSafe pc hy) xy
  by_contra out
  exact hy 0 (by omega) (.inr (wall pc hh t bq hu bu hx ys xy.symm out).2.symm)

theorem forbidOther [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (sm : leastBranch G c S T)
    (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u) :
    shield G c T b (LongHoleRoom.back p (c-1)) := by
  intro x hx sx j jc l
  obtain ⟨U,xu,w⟩ :=
    getBranch pc (reverseRoom t.parent) (bq.gateBack pc) (t.sub hu) bu (t.sub hx) sx jc l
  have sub := LongHoleSquare.sealSubset (holdBoundary pc hh t bq hu bu) w.room.outside w.conn xu hx
  have eq := Set.eq_of_subset_of_ncard_le sub (sm U _ _ w)
  exact w.room.outside (show u∈U from eq.symm ▸ hu) 0 (by omega) (.inr bu.symm)

theorem noFull [Fintype V] [DecidableRel G.Adj] (pc : 3≤c) (un : ¬stopped G c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (sm : leastBranch G c S T)
    (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u)
    (hx : x∈T) : ¬bad G p x c c := by
  intro l
  have rev := reverseRoom t.parent
  obtain ⟨y,j,e,sy,jc,k⟩ := fromFull pc un rev.path (bq.gateBack pc)
    (rev.outside (t.sub hx)) (LongHoleSquare.turn l)
  apply forbidOther pc hh t sm bq hu bu y _ sy j jc k
  exact e.elim (fun eq => eq.symm ▸ hx) (fun d => holdBoundary pc hh t bq hu bu x hx _ sy d.symm)

end LongHoleFork

namespace LongHoleFork
open LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T U D : Set V} {c m j : ℕ} {a b r u x z : V}
set_option maxHeartbeats 1400000

theorem center [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (un : ¬stopped G c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (sm : leastBranch G c S T)
    (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u)
    (hx : x∈T) (l : bad G (front a p) x c j) :
    ∃ r∈S, r∉T ∧ G.Adj r x ∧ G.Adj a r ∧ G.Adj b r ∧ bad G p r c c := by
  obtain ⟨r,e,l',miss⟩ := align t.room.path.walk (Nat.zero_le c) l
  have same : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  have k : bad G p r c c := by
    unfold bad at l' ⊢
    rwa [same] at l'
  have out : r∉T := fun ht => noFull pc un hh t sm bq hu bu ht k
  have rx := e.resolve_left (fun eq => out (eq.symm ▸ hx))
  have rs : r∈S := t.parent.closed _ (t.sub hx) _ (fun i hi =>
    miss (i+1) (by omega) (by omega)) rx.symm
  obtain ⟨ar,br⟩ := wall pc hh t bq hu bu hx rs rx out
  exact ⟨r,rs,out,rx,ar,br,k⟩

theorem separate [Fintype V] [DecidableRel G.Adj] (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (t : Branch G c S T p a) (sm : leastBranch G c S T)
    (bq : rearDoor G c p a b) (hu : u∈T) (bu : G.Adj b u)
    (w : Branch G c S U (LongHoleRoom.back p (c-1)) b) :
    ∀ x∈T, ∀ z∈U, ¬near G x z := by
  intro x hx z hz hit
  have cl := holdBoundary pc hh t bq hu bu
  have zt : z∈T := hit.elim (fun eq => eq ▸ hx)
    (fun xz => cl x hx _ (w.room.outside hz) xz)
  have sub := LongHoleSquare.sealSubset cl w.room.outside w.conn hz zt
  have eq := Set.eq_of_subset_of_ncard_le sub (sm U _ _ w)
  exact w.room.outside (show u∈U from eq.symm ▸ hu) 0 (by omega) (.inr bu.symm)

structure Fork (G : SimpleGraph V) (c : ℕ) (S T U : Set V) (p : ℕ → V) (a b r x z : V) : Prop where
  left : Branch G c S T p a
  right : Branch G c S U (LongHoleRoom.back p (c-1)) b
  minimal : leastBranch G c S T
  rear : rearDoor G c p a b
  reach : ∃ u∈T, G.Adj b u
  middle : r∈S
  first : G.Adj a r
  last : G.Adj b r
  loss : bad G p r c c
  before : G.Adj r x ∧ x∈T ∧ ∃ i≤c, bad G (front a p) x c i
  after : G.Adj r z ∧ z∈U ∧ ∃ j≤c, bad G (front b (LongHoleRoom.back p (c-1))) z c j
  apart : ∀ v∈T, ∀ w∈U, ¬near G v w
  blocked : shield G c T b (LongHoleRoom.back p (c-1))
  clear : ∀ v∈T, ¬bad G p v c c

theorem split [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (e : full G c m D) :
    ∃ S T U p a b r x z, S ⊆ D ∧ base G c S ∧ (G.induce S).Connected ∧
      Fork G c S T U p a b r x z := by
  obtain ⟨S,q,v,d,w,sd,bs,cs,room,hv,l,gd,hw,dw⟩ := shrink hc e
  obtain ⟨T,p,a,t,sm⟩ := pick pc un room hv l gd hw dw
  obtain ⟨b,u,bq,hu,bu⟩ := LongHoleFork.opposite pc bs t
  obtain ⟨x,hx,i,ic,lx⟩ := t.loss
  obtain ⟨r,hr,out,rx,ar,br,lr⟩ := center pc un hh t sm bq hu bu hx lx
  have rev := reverseRoom t.parent
  obtain ⟨z,j,zr,sz,jc,lz⟩ := fromFull pc un rev.path (bq.gateBack pc)
    (rev.outside hr) (LongHoleSquare.turn lr)
  have rz := (zr.resolve_left (fun eq => sz 0 (by omega)
    (.inr (eq.symm ▸ br.symm)))).symm
  have zs := rev.closed _ hr _ (dropSafe pc sz) rz
  obtain ⟨U,hz,w⟩ := getBranch pc rev (bq.gateBack pc) hr br zs sz jc lz
  exact ⟨S,T,U,p,a,b,r,x,z,sd,bs,cs,t,w,sm,bq,⟨u,hu,bu⟩,hr,ar,br,lr,
    ⟨rx,hx,i,ic,lx⟩,⟨rz,hz,j,jc,lz⟩,separate pc hh t sm bq hu bu w,
    forbidOther pc hh t sm bq hu bu,fun _ hy => noFull pc un hh t sm bq hu bu hy⟩

theorem high [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (t : Branch G c S T p a) :
    ∃ x∈T, c+2 ≤ G.degree x ∧ Active G c x := by
  obtain ⟨x,hx,j,jc,l⟩ := t.loss
  exact extract hc pc hh (show mark G c c T from
    ⟨_,x,t.room,hx,.inr ⟨rfl,j,jc,l⟩⟩)

end LongHoleFork

theorem long_hole_unblocked_loss_forces_opposite_branches {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (m : ℕ) (D : Set V) (e : LongHoleFork.full G c m D) :
    ∃ S T U p a b r x z, S ⊆ D ∧ LongHoleFork.base G c S ∧ (G.induce S).Connected ∧
      LongHoleFork.Fork G c S T U p a b r x z ∧
      (∃ v∈T, c+2 ≤ G.degree v ∧ LongHoleRoom.Active G c v) ∧
      (∃ w∈U, c+2 ≤ G.degree w ∧ LongHoleRoom.Active G c w) := by
  obtain ⟨S,T,U,p,a,b,r,x,z,sd,bs,cs,f⟩ := LongHoleFork.split hc pc hh un e
  exact ⟨S,T,U,p,a,b,r,x,z,sd,bs,cs,f,LongHoleFork.high hc pc hh f.left,
    LongHoleFork.high hc pc hh f.right⟩

import AFTD.Prelude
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
# long_hole_three_cop_failure_forces_high_degree_asteroidal_triple

Topic: graphs   Node: 2222583fe6b7

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for cutoffs at least seven. Uses the induced path pursuit of OP-606 and the minimum region in long_hole_cop_loss_forces_high_degree_in_same_component.

If a finite connected simple graph without induced cycles of length seven or more needs at least four cops, then it has an asteroidal triple of vertices of degree at least five, each on an induced six-cycle or adjacent to just the two ends of one edge on such a cycle, outside the cycle. The cycles can differ. An asteroidal triple means that each pair can be joined in the graph after deleting the third vertex and its neighbors.
-/

namespace LongHoleTurn
open LongHoleTrace LongHoleRoom LongHolePair LongHoleSweep LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {x y u v w z r : V} {p : ℕ → V}
  {k m a i j : ℕ} {S T : Set V}
set_option maxHeartbeats 1500000

structure Geo (G : SimpleGraph V) (x y : V) (p : ℕ → V) (m : ℕ) : Prop where
  walk : line G p
  start : p 0=x
  last : p m=y
  layer : ∀ i, i≤ m → G.dist x (p i)=i

theorem Geo.far (g : Geo G x y p m) (ij : i+2≤ j) (jm : j≤ m) :
    ¬near G (p i) (p j) := by
  intro n
  have t := (HolePacking.mild n x).1
  rw [g.layer i (by omega),g.layer _ jm] at t
  omega

theorem Geo.path (g : Geo G x y p m) : Path G p m := by
  refine ⟨g.walk,?_,fun _ _ lo hi => g.far lo hi⟩
  intro i hi
  apply (g.walk i).resolve_left
  intro e
  have t := g.layer i hi.le
  rw [e,g.layer (i+1) hi] at t
  omega

theorem alone (h : ¬near G v x) : avoids G x v v := by
  refine ⟨{v},rfl,rfl,?_,?_⟩
  · refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨v,rfl⟩,?_⟩
    intro u
    have eq : u=⟨v,rfl⟩ := Subtype.ext (show u.val=v from u.property)
    rw [eq]
  intro w hw
  rw [show w=v from hw]
  exact h

theorem rev (h : avoids G x v w) : avoids G x w v := by
  obtain ⟨D,dv,dw,cs,miss⟩ := h
  exact ⟨D,dw,dv,cs,miss⟩

theorem reach (h : avoids G x v u) (e : near G u w) (safe : ¬near G w x) :
    avoids G x v w := by
  rcases e with eq|e
  · exact eq ▸ h
  obtain ⟨D,dv,du,cs,miss⟩ := h
  refine ⟨insert w D,Set.mem_insert_of_mem _ dv,Set.mem_insert _ _,
    addNeighbor cs du e.symm,?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with eq|t
  · exact eq.symm ▸ safe
  exact miss z t

theorem along (g : Geo G x y p m) (lo : i≤ j) (a : avoids G z u (p i))
    (off : ∀ t, i< t → t≤ j → ¬near G (p t) z) : avoids G z u (p j) := by
  induction j, lo using Nat.le_induction with
  | base => exact a
  | succ j ij ih =>
    exact reach (ih (fun t l h => off t l (by omega))) (g.walk j) (off _ (by omega) le_rfl)

theorem firstAvoid (g : Geo G x y p m) (_im : i≤ m)
    (off : ∀ t, t≤ i → ¬near G (p t) z) : avoids G z x (p i) := by
  have a := alone (off 0 (by omega))
  apply along g (Nat.zero_le i) _ (fun t _ h => off t h)
  rwa [g.start] at a ⊢


theorem fromHere [Fintype V] [DecidableRel G.Adj] (h : avoids G x v y) (cv : (G.induce S).Connected)
    (sv : v∈S) (su : u∈S) (out : ∀ w∈S, ¬near G w x) : avoids G x u y := by
  obtain ⟨D,dv,dy,cd,miss⟩ := h
  obtain ⟨T,vt,sub,cl,ct⟩ := HolePacking.region (D:={a | ¬near G a x}) (v:=v) (out _ sv) G
  have st := LongHoleSquare.sealSubset cl (show S ⊆ {a | ¬near G a x} from fun b hb => out b hb) cv sv vt
  have dt := LongHoleSquare.sealSubset cl (show D ⊆ {a | ¬near G a x} from fun b hb => miss b hb) cd dv vt
  exact ⟨T,st su,dt dy,ct,fun _ ht => sub ht⟩

def High (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :=
  5 ≤ G.degree v ∧ Active G 3 v

def Trio (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :=
  ∃ x y z, High G x ∧ High G y ∧ High G z ∧ avoids G x y z ∧ avoids G y x z ∧ avoids G z x y

def Next (G : SimpleGraph V) (p : ℕ → V) (a : ℕ) : Prop :=
  ∃ r S, lose G 3 p a r ∧ r∈S ∧ Room G (strip p a) S 2 ∧ (G.induce S).Connected ∧
    ∃ v∈S, near G v (p (a+3))

end LongHoleTurn

namespace LongHoleTurn
open LongHoleTrace LongHoleRoom LongHolePair LongHoleSweep LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {x y u v w z r : V} {p : ℕ → V}
  {k m a i j : ℕ} {S T : Set V}
set_option maxHeartbeats 1600000

def posted (G : SimpleGraph V) (u y : V) : Prop :=
  ∃ (C : Fin 3 → V) (r : V), C 0 = u ∧ ¬CopsCanWinFrom G 3 C r ∧ avoids G u r y

theorem transfer {C D : Fin 3 → V} (l : ¬CopsCanWinFrom G 3 C r)
    (mv : ∀ i, near G (C i) (D i)) (fixed : D 0=u) (ay : avoids G u r y) :
    ∃ w, ¬CopsCanWinFrom G 3 D w ∧ avoids G u w y := by
  obtain ⟨w,e,t⟩ : ∃ w, near G r w ∧ ¬CopsCanWinFrom G 3 D w := by
    by_contra! no
    exact l (.step _ _ _ (fun i => (mv i).imp_left Eq.symm)
      (fun z h => no z (h.imp_left Eq.symm)))
  refine ⟨w,t,rev (reach (rev ay) e ?_)⟩
  intro hit
  exact t (Op606Rotation.covered_win ⟨0,by rw [fixed]; exact flip hit⟩)

variable [Fintype V] [DecidableRel G.Adj]

theorem deploy (hc : G.Connected) (g : Geo G x y p m) (post : posted G (p k) y) :
    ∃ w, lose G 3 p k w ∧ avoids G (p k) w y := by
  obtain ⟨C,r,e,l,a⟩ := post
  obtain ⟨U,hr,sub,cl,conn⟩ := HolePacking.region (D:={v | ¬near G v (p k)}) (v:=r)
    (by obtain ⟨_,h,_,_,f⟩ := a; exact f _ h) G
  let q := fun _ : ℕ => p k
  have cl' : HolePacking.sealed G (safe G q 0) U :=
    fun _ h _ hy => cl _ h _ (hy 0 le_rfl)
  obtain ⟨z,hz,w⟩ := LongHoleLocal.settle hc (by decide : 0< 3) cl' hr C
    (fun i hi => by rw [show i=0 from Fin.ext (by dsimp; omega)]; exact e) l
  have az := fromHere a conn hr hz (fun _ h => sub h)
  let D (i : Fin 3) := p (k+min i.val 1)
  have step (i : Fin 3) : near G (hold 3 0 q i) (D i) := by
    change near G (p k) (p (k+min i.val 1))
    exact LongHoleRoom.move g.walk _ _ (by omega) (by omega)
  obtain ⟨w',l',a'⟩ := transfer w step rfl az
  exact transfer (D:=fun i => p (k+i.val)) l'
    (fun i => LongHoleRoom.move g.walk _ _ (by omega) (by omega)) rfl a'

omit [Fintype V] [DecidableRel G.Adj] in
theorem rightPath (g : Geo G x y p m) (am : a+3≤ m)
    (i : ℕ) (lo : a≤ i) (hi : i≤ a+1)
    (cs : (G.induce S).Connected) (room : Room G (strip p a) S 2)
    (hr : r∈S) (hv : v∈S) (e : near G v (p (a+3))) :
    avoids G (p i) r y := by
  have clear (w) (hw : w∈S) : ¬near G w (p i) := by
    have q := room.outside hw (i-a) (by omega)
    rwa [strip,Nat.add_sub_of_le lo] at q
  have t : avoids G (p i) r v := ⟨S,hr,hv,cs,clear⟩
  have d (j) (jl : a+3≤ j) (jm : j≤ m) : ¬near G (p j) (p i) :=
    fun n => g.far (by omega : i+2≤ j) jm (flip n)
  have h := along g am (reach t e (d _ le_rfl am)) (fun j l b => d _ l.le b)
  rwa [g.last] at h

omit [DecidableRel G.Adj] in
theorem takeWindow (g : Geo G x y p m) (am : a+2≤ m)
    (l : lose G 3 p a r) :
    ∃ S, r∈S ∧ Room G (strip p a) S 2 ∧ (G.induce S).Connected := by
  obtain ⟨S,hr,s,cl,cs⟩ := HolePacking.region (free l (by omega)) G
  exact ⟨S,hr,⟨partPath g.path am,s,cl⟩,cs⟩

theorem contact (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (am : a+2≤ m) (cv : covers G 3 m p)
    (l : lose G 3 p a r) (hr : r∈S) (room : Room G (strip p a) S 2) :
    ∃ z∈S, High G z ∧
      ((0< a ∧ near G z (p (a-1))) ∨
       (∃ i≤ m, i+2≤ a ∧ near G z (p i)) ∨
       (a+3≤ m ∧ ∃ w∈S, near G w (p (a+3)))) := by
  have q : quiet G 3 2 (strip p a) r := by
    have eq : hold 3 2 (strip p a)=fun i : Fin 3 => p (a+i.val) := by
      funext i
      simp only [hold,strip,min_eq_left (by omega : i.val≤ 2)]
    unfold quiet
    rw [eq]
    exact l
  obtain ⟨z,hz,d,ac⟩ := LongHoleLocal.extract hc (by decide : 3≤(3:ℕ)) hh
    (show mark G 3 2 S from ⟨_,r,room,hr,.inl ⟨by decide,q⟩⟩)
  obtain ⟨i,im,hit⟩ := cv z d ac
  refine ⟨z,hz,⟨d,ac⟩,?_⟩
  by_cases lt : i< a
  · by_cases last : i=a-1
    · exact .inl ⟨by omega,last ▸ hit⟩
    exact .inr (.inl ⟨i,im,by omega,hit⟩)
  have hi : a+3≤ i := by
    by_contra no
    have t := room.outside hz (i-a) (by omega)
    rw [strip,Nat.add_sub_of_le (by omega : a≤ i)] at t
    exact t hit
  right; right
  by_cases eq : a+3=i
  · exact ⟨by omega,z,hz,eq.symm ▸ hit⟩
  have safe (j) (hj : a+3< j) (jm : j≤ m) : p j ∈ safe G (strip p a) 2 :=
    fun t ht e => g.far (by omega : a+t+2≤ j) jm (flip e)
  have mem : p i∈S := hit.elim (fun t => t ▸ hz)
    (fun d => room.closed _ hz _ (safe _ (by omega) im) d)
  have walk (j) (up : j≤ i) (lo : a+3< j) : p j∈S := by
    induction up using Nat.decreasingInduction with
    | self => exact mem
    | of_succ j h ih =>
      exact room.closed _ (ih (by omega)) _ (safe j lo (by omega)) (g.path.edge j (by omega)).symm
  exact ⟨by omega,p (a+4),walk _ (by omega) (by omega),.inr (g.path.edge _ (by omega)).symm⟩
end LongHoleTurn

namespace LongHoleTurn
open LongHoleTrace LongHoleRoom LongHolePair LongHoleSweep LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {x y u v w z r : V} {p : ℕ → V}
  {k m a i j : ℕ} {S T : Set V}
set_option maxHeartbeats 1600000

def Runs (G : SimpleGraph V) (m : ℕ) (p : ℕ → V) (a : ℕ) : Prop :=
  a+3 ≤ m ∧ Next G p a

def Barrier (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V) :=
  ∀ z, High G z → ¬avoids G z x y
variable [Fintype V] [DecidableRel G.Adj]

theorem cover (g : Geo G x y p m) (sep : Barrier G x y) : covers G 3 m p := by
  intro z d h
  by_contra! no
  apply sep z ⟨d,h⟩
  have t := firstAvoid g (le_refl m) (fun i b e => no i b (flip e))
  rwa [g.last] at t

theorem start (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (cv : covers G 3 m p) (hl : ¬HasCopWinStrategy G 3) :
    Runs G m p 0 := by
  have loss (C : Fin 3 → V) : ∃ r, ¬CopsCanWinFrom G 3 C r := by
    by_contra! no
    exact hl ⟨C,no⟩
  by_cases short : m< 3
  · obtain ⟨r,l⟩ := loss (hold 3 m p)
    have fr : r∈safe G p m := by
      intro i hi hit
      apply l
      apply Op606Rotation.covered_win
      refine ⟨⟨i,by omega⟩,flip ?_⟩
      change near G r (p (min i m))
      rwa [min_eq_left hi]
    have room : Room G p (safe G p m) m := ⟨g.path,Set.Subset.rfl,fun _ _ _ hv _ => hv⟩
    have mk : mark G 3 m (safe G p m) := ⟨p,r,room,fr,.inl ⟨short,l⟩⟩
    obtain ⟨v,hv,d,ac⟩ := LongHoleLocal.extract hc (by decide) hh mk
    obtain ⟨i,im,t⟩ := cv v d ac
    exact (hv _ im t).elim
  obtain ⟨r,l⟩ := loss (fun i => p (0+i.val))
  have t : lose G 3 p 0 r := l
  obtain ⟨S,hr,room,cs⟩ := takeWindow g (by omega) t
  rcases sides hc (by decide) hh g.path cv (by omega) t hr room.closed with ⟨h,_⟩|⟨b,f⟩
  · omega
  exact ⟨b,r,S,t,hr,room,cs,f⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem postRun (g : Geo G x y p m) (h : Runs G m p a)
    (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+1) : posted G (p i) y := by
  obtain ⟨am,r,S,l,hr,room,cs,v,hv,e⟩ := h
  let d : Fin 3 := ⟨i-a,by omega⟩
  let C (j : Fin 3) := p (a+j.val)
  let f := Equiv.swap (0 : Fin 3) d
  refine ⟨fun j => C (f j),r,?_,?_,rightPath g am i lo hi cs room hr hv e⟩
  · simp only [f,Equiv.swap_apply_left,C,d,Nat.add_sub_of_le lo]
  intro w
  have b := Op606Triangle.reindex f.symm w
  simp only [Equiv.apply_symm_apply] at b
  exact l b

theorem launch (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (sep : Barrier G x y) (no : ¬Trio G)
    (hy : High G y) (hk : High G (p k)) (km : k ≤ m) (post : posted G (p k) y) :
    Runs G m p k := by
  have wide : k+2 ≤ m := by
    obtain ⟨C,r,_,_,D,_,yd,_,off⟩ := post
    by_contra narrow
    apply off y yd
    rw [← g.last]
    exact LongHoleRoom.move g.walk _ _ (by omega) (by omega)
  obtain ⟨r,l,ay⟩ := deploy hc g post
  obtain ⟨S,hr,room,cs⟩ := takeWindow g wide l
  obtain ⟨z,hz,h,alt⟩ := contact hc hh g wide (cover g sep) l hr room
  have zy := fromHere ay cs hr hz (fun _ t => room.outside t 0 (by decide))
  rcases alt with ⟨pk,e⟩|⟨i,im,early,e⟩|⟨b,f⟩
  · have clear (t) (lo : k ≤ t) (hi : t ≤ m) : ¬near G (p t) z := by
      intro n
      by_cases small : t ≤ k+2
      · have pz := room.outside hz (t-k) (by omega)
        rw [strip,Nat.add_sub_of_le lo] at pz
        exact pz (flip n)
      have a := HolePacking.mild e x
      have b := HolePacking.mild n x
      rw [g.layer (k-1) (by omega)] at a
      rw [g.layer _ hi] at b
      omega
    have ky := along g km (alone (clear _ le_rfl km)) (fun t a b => clear _ a.le b)
    have yz := clear _ km le_rfl
    rw [g.last] at ky yz
    have far (t) (b : t ≤ k) : ¬near G (p t) y := by
      rw [← g.last]
      exact g.far (by omega) le_rfl
    have kz := reach (reach (alone (far _ le_rfl)) (flip (show near G (p (k-1)) (p k) by
      simpa only [Nat.sub_add_cancel pk] using g.walk (k-1))) (far _ (by omega)))
        (flip e) (fun n => yz (flip n))
    exact (no ⟨p k,y,z,hk,hy,h,rev zy,kz,ky⟩).elim
  · have xz := reach (firstAvoid g im (fun t h => g.far (by omega) km))
      (flip e) (room.outside hz 0 (by decide))
    obtain ⟨D,xd,zd,cd,od⟩ := xz
    exact (sep _ hk (fromHere zy cd zd xd od)).elim
  exact ⟨b,r,S,l,hr,room,cs,f⟩

end LongHoleTurn

namespace LongHoleTurn
open LongHoleTrace LongHoleRoom LongHolePair LongHoleSweep LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {x y u v w z r : V} {p : ℕ → V}
  {k m a i j : ℕ} {S T : Set V}
set_option maxHeartbeats 1600000
variable [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem addContact (cs : (G.induce S).Connected) (hv : v∈S) (e : near G v w) :
    (G.induce (insert w S)).Connected := by
  rcases e with rfl|ed
  · rwa [Set.insert_eq_of_mem hv]
  exact addNeighbor cs hv ed.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem metric (hc : G.Connected) (g : Geo G x y p m) (im : i ≤ m) (jm : j ≤ m) :
    j ≤ i + G.dist (p i) (p j) := by
  have t : G.dist x (p j) ≤ G.dist x (p i)+G.dist (p i) (p j) := hc.dist_triangle
  rwa [g.layer _ jm,g.layer _ im] at t

omit [DecidableRel G.Adj] in
theorem noRear (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (am : a+3 ≤ m) (cs : (G.induce S).Connected)
    (room : Room G (strip p a) S 2) (hv : v∈S) (e : near G v (p (a+3))) :
    0 < a → ∀ z∈S, ¬near G z (p (a-1)) := by
  intro pa z hz hit
  have h8 : ¬HasHoleOfLengthAtLeast G (4+4) := by
    rintro ⟨n,b,t⟩
    exact hh ⟨n,by omega,t⟩
  have h : Path G (strip p (a-1)) 4 := partPath g.path (by omega)
  have d : G.dist (p (a-1)) (p (a+3)) ≤ 3 := by
    have t := addContact (addContact cs hv e) (Set.mem_insert_of_mem _ hz) hit
    have eq : strip p (a-1) 4=p (a+3) := by rw [strip,show a-1+4=a+3 by omega]
    rw [← eq] at t ⊢
    apply bridge (by decide) h8 h t (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    intro b hb left right j jl jr
    have bs := (Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp hb).resolve_left left)).resolve_left right
    have w := room.outside bs (j-1) (by omega)
    rwa [strip,show a-1+j=a+(j-1) by omega]
  have t := metric hc g (by omega : a-1 ≤ m) am
  omega

theorem stoppedAt (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (am : a+3 ≤ m) (cv : covers G 3 m p)
    (l : lose G 3 p a r) (hr : r∈S) (cs : (G.induce S).Connected)
    (room : Room G (strip p a) S 2) (hv : v∈S) (e : near G v (p (a+3)))
    (fail : ¬Runs G m p (a+1)) : G.Adj (p (a+3)) r ∧ High G r := by
  by_contra no
  have obs : ∀ T, mark G 3 3 T → ∃ z∈T, ∃ i ≤ m, near G z (p i) := by
    intro D mk
    obtain ⟨z,hz,d,ac⟩ := LongHoleLocal.extract hc (by decide) hh mk
    exact ⟨z,hz,cv z d ac⟩
  have eq (b : ℕ) : LongHoleRoom.roster 3 3 (strip p b) = fun i : Fin 3 => p (b+i.val) := by
    funext i
    simp only [LongHoleRoom.roster,pos,if_pos i.isLt,strip]
  have ll : bad G (strip p a) r 3 3 := by rw [bad,eq]; exact l
  obtain ⟨T,ts,t,conn,⟨y,yt,j,jc,k⟩,bm,u,ut,bu⟩ :=
    LongHoleBeyond.continueRight (c:=3) (by decide) (fun q => no q.2) g.path obs
      am ll hr room (noRear hc hh g am cs room hv e)
  have gb : gate G (LongHoleRoom.back (strip p a) 3) 3 (p (a+3+1)) := by
    apply endGate
    · exact (g.path.edge _ (by omega : a+3< m)).symm
    exact fun i hi hit => g.far (by omega : a+i+2 ≤ a+3+1) bm (flip hit)
  have d := metric hc g (by omega : a ≤ m) bm
  have cl := LongHoleBeyond.holdShift (by decide) hh t conn ut bu gb
    (by change 2 < G.dist (p a) (p (a+3+1)); omega)
  obtain ⟨z,zt,kz⟩ := LongHoleBeyond.alignRight (by decide) t yt k cl
  have eq' : strip (strip p a) 1=strip p (a+1) := by
    funext i
    simp only [strip,Nat.add_assoc]
  rw [eq'] at cl kz
  rw [bad,eq] at kz
  apply fail
  refine ⟨by omega,z,T,kz,zt,⟨partPath g.path (by omega),?_,cl⟩,conn,u,ut,.inr bu.symm⟩
  intro v hv i hi hit
  apply t.outside hv (1+i) (by omega)
  rwa [strip,← Nat.add_assoc]

theorem endContact (hh : ¬HasHoleOfLengthAtLeast G 7)
    (h : Path G p 3) (cs : (G.induce S).Connected)
    (clear : ∀ v∈S, ∀ i, 0 < i → i ≤ 3 → ¬near G v (p i))
    (hv : v∈S) (e : near G v (p 0))
    (hw : w∈S) (hit : G.Adj w z) (dz : G.Adj z (p 3))
    (off : ∀ i, i< 3 → ¬near G z (p i)) :
    ∃ u∈S, G.Adj u (p 0) ∧ G.Adj u z := by
  have va := e.resolve_left (fun eq => clear _ hv 1 (by decide) (by decide)
    (.inr (show G.Adj v (p 1) by rw [eq]; exact h.edge 0 (by decide))))
  have diff (b) (hb : b∈S) : b≠z := fun eq =>
    clear _ hb 3 (by decide) le_rfl (.inr (eq.symm ▸ dz))
  by_cases vz : near G v z
  · exact ⟨v,hv,va,vz.resolve_left (diff v hv)⟩
  obtain ⟨T,vt,sub,cl,ct⟩ := HolePacking.region
    (D:={u | u∈S ∧ ¬near G u z}) (v:=v) ⟨hv,vz⟩ G
  have boundary : ∃ u∈S, G.Adj u z ∧ ∃ b∈T, G.Adj u b := by
    by_contra none
    have close : HolePacking.sealed G S T := by
      intro b hb u hu bu
      exact cl _ hb _ ⟨hu,fun n =>
        none ⟨u,hu,n.resolve_left (diff u hu),b,hb,bu.symm⟩⟩ bu
    exact (sub (LongHoleSquare.sealSubset close Set.Subset.rfl cs hv vt hw)).2 (.inr hit)
  obtain ⟨u,us,uz,b,bt,ub⟩ := boundary
  let q := LongHoleRoom.back (strip p 1) 2
  have mid : Path G (strip p 1) 2 := partPath h (by decide)
  have rm : Room G (strip p 1) (safe G (strip p 1) 2) 2 :=
    ⟨mid,Set.Subset.rfl,fun _ _ _ hy _ => hy⟩
  have gateZ : gate G q 2 z := by
    refine ⟨dz,?_⟩
    intro i lo hi
    exact off (1+(2-i)) (by omega)
  have qpath : Path G (front z q) 3 := LongHoleFork.pushPath (by decide) (reverseRoom rm).path gateZ
  have midOff (l) (hl : l∈S) (i) (lo : 0 < i) (hi : i ≤ 3) :
      ¬near G l (front z q i) := by
    cases i with
    | zero => omega
    | succ i => exact clear l hl (1+(2-i)) (by omega) (by omega)
  have gu : gate G (front z q) 3 u := ⟨uz,midOff _ us⟩
  have st : T ⊆ safe G (front z q) 3 := by
    rintro t ht (_|i) hi
    · exact (sub ht).2
    exact midOff _ (sub ht).1 _ (by omega) hi
  refine ⟨u,us,LongHoleRoom.cross (by decide) hh qpath gu bt ub st ct vt va (h.edge 0 (by decide)) ?_,uz⟩
  rintro (_|i) hi
  · exact fun n => off 0 (by decide) (flip n)
  exact h.far 0 (1+(2-i)) (by omega) (by omega)

theorem detour (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (cv : covers G 3 m p) (run : Runs G m p a)
    (fail : ¬Runs G m p (a+1)) :
    ∃ w r, High G r ∧ G.Adj (p a) w ∧ G.Adj w r ∧ G.Adj r (p (a+3)) ∧
      r∈safe G (strip p a) 2 ∧ w∈safe G (strip p (a+1)) 2 := by
  obtain ⟨am,r,S,l,hr,room,cs,v,hv,e⟩ := run
  obtain ⟨dr,hi⟩ := stoppedAt hc hh g am cv l hr cs room hv e fail
  obtain ⟨u,ru,lu⟩ := LongHoleSweep.slide g.path l
  obtain ⟨T,ut,t,ct⟩ := takeWindow g (by omega) lu
  have ur : G.Adj u r := (ru.resolve_left (fun eq => t.outside ut 2 le_rfl
    (.inr (show G.Adj u (p (a+3)) by rw [← eq]; exact dr.symm)))).symm
  rcases sides hc (by decide) hh g.path cv (by omega) lu ut t.closed with ⟨_,z,zt,ez⟩|⟨b,f⟩
  · rw [Nat.add_sub_cancel] at ez
    have cl (v) (hv : v∈T) (i) (lo : 0 < i) (up : i ≤ 3) :
        ¬near G v (strip p a i) := by
      have b := t.outside hv (i-1) (by omega)
      rwa [strip,show a+1+(i-1)=a+i by omega] at b
    obtain ⟨w,wt,wa,wr⟩ := endContact hh (partPath g.path am) ct cl zt ez ut ur dr.symm
      (fun i h => room.outside hr i (by omega))
    exact ⟨w,r,hi,wa.symm,wr,dr.symm,room.outside hr,t.outside wt⟩
  exact (fail ⟨b,u,T,lu,ut,t,ct,f⟩).elim

end LongHoleTurn

namespace LongHoleTurn
open LongHoleTrace LongHoleRoom LongHolePair LongHoleSweep LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {x y u v w z r : V} {p : ℕ → V}
  {k m a i j : ℕ} {S T : Set V}
set_option maxHeartbeats 1800000

theorem layerTwo (g : Geo G x y p m) (am : a+3 ≤ m)
    (aw : G.Adj (p a) w) (wr : G.Adj w r) (rd : G.Adj r (p (a+3))) :
    G.dist x w = a+1 ∧ G.dist x r = a+2 := by
  have b := (HolePacking.mild (G:=G) (.inr aw) x).1
  have c := (HolePacking.mild (G:=G) (.inr wr) x).1
  have d := (HolePacking.mild (G:=G) (.inr rd) x).1
  rw [g.layer a (by omega)] at b
  rw [g.layer _ am] at d
  omega

theorem changeRoute (g : Geo G x y p m) (am : a+3 ≤ m)
    (aw : G.Adj (p a) w) (wr : G.Adj w r) (rd : G.Adj r (p (a+3))) :
    ∃ q, Geo G x y q m ∧ (∀ i, i ≤ a → q i=p i) ∧ q (a+1)=w ∧ q (a+2)=r ∧
      q (a+3)=p (a+3) := by
  let q (t : ℕ) := if t=a+1 then w else if t=a+2 then r else p t
  have keep (t) (h : t≤ a ∨ a+3 ≤ t) : q t=p t := by
    unfold q
    split_ifs <;> first | rfl | omega
  have qw : q (a+1)=w := by simp [q]
  have qr : q (a+2)=r := by simp [q]
  have qd : q (a+3)=p (a+3) := keep _ (.inr le_rfl)
  refine ⟨q,⟨?_,(keep _ (.inl (Nat.zero_le _))).trans g.start,(keep _ (.inr am)).trans g.last,?_⟩,
    fun i h => keep i (.inl h),qw,qr,qd⟩
  · intro i
    by_cases ia : i=a
    · subst i
      rw [keep _ (.inl le_rfl),qw]
      exact .inr aw
    by_cases ib : i=a+1
    · subst i
      rw [qw,qr]
      exact .inr wr
    by_cases ic : i=a+2
    · subst i
      rw [qr,qd]
      exact .inr rd
    rw [keep i (by omega),keep (i+1) (by omega)]
    exact g.walk _
  intro i im
  obtain ⟨dw,dr⟩ := layerTwo g am aw wr rd
  unfold q
  split_ifs with l t
  · exact dw.trans l.symm
  · exact dr.trans t.symm
  exact g.layer i im

theorem travel (g : Geo G x y p m) (am : a+3 ≤ m) (aw : G.Adj (p a) w)
    (wr : G.Adj w r) (dz : G.dist x z=a+2) (wz : ¬near G w z)
    (rz : ¬near G r z) : avoids G z x r := by
  have safe (i) (b : i ≤ a) : ¬near G (p i) z := by
    intro n
    have t := (HolePacking.mild n x).1
    rw [dz,g.layer i (by omega)] at t
    omega
  exact reach (reach (firstAvoid g (by omega : a ≤ m) safe) (.inr aw) wz) (.inr wr) rz

variable [Fintype V] [DecidableRel G.Adj]

theorem finish (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (g : Geo G x y p m) (sep : Barrier G x y) (hx : High G x)
    (ka : k ≤ a) (run : Runs G m p a) (fail : ¬Runs G m p (a+1))
    (all : ∀ q, Geo G x y q m → q k=p k → Runs G m q a)
    (maximal : ∀ q, Geo G x y q m → ∀ i, i ≤ m → High G (q i) → posted G (q i) y → i ≤ k) :
    Trio G := by
  have am := run.1
  obtain ⟨w,r,hr,aw,wr,rd,_,_⟩ := detour hc hh g (cover g sep) run fail
  obtain ⟨q,gq,pre,qw,qr,qd⟩ := changeRoute g am aw wr rd
  have fail' : ¬Runs G m q (a+1) := by
    intro ok
    have high : High G (q (a+2)) := by rwa [qr]
    have t := maximal q gq (a+2) (by omega) high (postRun gq ok _ (by omega) le_rfl)
    omega
  obtain ⟨v,z,hz,av,vz,zd,sz,sv⟩ := detour hc hh gq (cover gq sep) (all q gq (pre k ka)) fail'
  rw [pre _ le_rfl] at av
  rw [qd] at zd
  have zw : ¬near G z w := by rw [← qw]; exact sz 1 (by decide)
  have zr : ¬near G z r := by rw [← qr]; exact sz 2 (by decide)
  have vr : ¬near G v r := by rw [← qr]; exact sv 1 (by decide)
  have dr := (layerTwo g am aw wr rd).2
  have dz := (layerTwo g am av vz zd).2
  have far (t) (h : 2 ≤ G.dist x t) : ¬near G t x := by
    intro n
    have b := (HolePacking.mild n x).2
    rw [SimpleGraph.dist_self] at b
    omega
  have rx := far r (by omega)
  have dx := far (p (a+3)) (by rw [g.layer _ am]; omega)
  have zx := far z (by omega)
  exact ⟨x,r,z,hx,hr,hz,reach (reach (alone rx) (.inr rd) dx) (.inr zd.symm) zx,
    travel g am av vz dr vr zr,travel g am aw wr dz (fun e => zw (flip e)) (fun e => zr (flip e))⟩

theorem useBarrier (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (hl : ¬HasCopWinStrategy G 3) (hx : High G x) (hy : High G y)
    (sep : Barrier G x y) (no : ¬Trio G) : False := by
  classical
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x y
  let m := w.length
  have g : Geo G x y w.getVert m := by
    refine ⟨HolePacking.stride w,w.getVert_zero,w.getVert_length,?_⟩
    exact fun i hi => (HolePacking.geo hc w hw i hi).1
  let Ready (i : ℕ) := ∃ q, Geo G x y q m ∧ High G (q i) ∧ posted G (q i) y
  let A := (Finset.range (m+1)).filter Ready
  have nz : A.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),w.getVert,g,?_,?_⟩⟩
    · rwa [g.start]
    exact postRun g (start hc hh g (cover g sep) hl) 0 le_rfl (by omega)
  let k := A.max' nz
  have inA := Finset.mem_filter.mp (show k∈A from Finset.max'_mem A nz)
  have km : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp inA.1)
  have maximal (q) (gq : Geo G x y q m) (i) (b : i ≤ m) (hi : High G (q i))
      (post : posted G (q i) y) : i ≤ k :=
    Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),q,gq,hi,post⟩)
  obtain ⟨p,gp,hk,post⟩ := inA.2
  let F (a : ℕ) := k ≤ a ∧ ∃ q, Geo G x y q m ∧ q k=p k ∧ ¬Runs G m q (a+1)
  have someFail : ∃ a, F a := ⟨m,km,p,gp,rfl,fun h => by have t := h.1; omega⟩
  let a := Nat.find someFail
  obtain ⟨ka,q,gq,eq,fail⟩ := (show F a from Nat.find_spec someFail)
  have runs (t) (gt : Geo G x y t m) (ok : t k=p k) : Runs G m t a := by
    by_cases e : a=k
    · rw [e]
      exact launch hc hh gt sep no hy (by rwa [ok]) km (by rwa [ok])
    by_contra h
    have b : a ≤ a-1 := Nat.find_min' someFail
      ⟨by omega,t,gt,ok,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]⟩
    omega
  exact no (finish hc hh gq sep hx ka (runs q gq eq) fail
    (fun t gt e => runs t gt (e.trans eq)) maximal)

theorem three (hc : G.Connected) (hh : ¬HasHoleOfLengthAtLeast G 7)
    (hl : ¬HasCopWinStrategy G 3) : Trio G := by
  have non : ∃ x, High G x :=
    long_hole_cop_failure_forces_high_degree_on_hole_or_cap G hc 3 (by decide) hh hl
  by_contra no
  apply no
  apply LongHoleSweep.ast G (High G) non
  intro x y hx hy
  by_contra! sep
  exact useBarrier hc hh hl hx hy sep no

end LongHoleTurn

theorem long_hole_three_cop_failure_forces_high_degree_asteroidal_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hh : ¬HasHoleOfLengthAtLeast G 7) (hl : ¬HasCopWinStrategy G 3) :
    ∃ x y z : V, (∀ v, v=x ∨ v=y ∨ v=z → 5 ≤ G.degree v ∧
      ∃ g : SimpleGraph.cycleGraph 6 ↪g G,
        v = g ⟨1,by omega⟩ ∨
        (∀ i, v ≠ g i ∧ (G.Adj v (g i) ↔ i.val=0 ∨ i.val=1))) ∧
      (∃ S : Set V, y∈S ∧ z∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠x ∧ ¬G.Adj u x) ∧
      (∃ S : Set V, x∈S ∧ z∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠y ∧ ¬G.Adj u y) ∧
      (∃ S : Set V, x∈S ∧ y∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠z ∧ ¬G.Adj u z) := by
  obtain ⟨x,y,z,hx,hy,hz,s,t,u⟩ := LongHoleTurn.three hc hh hl
  have cvt (a b d : V) (e : LongHoleSweep.avoids G a b d) :
      ∃ S : Set V, b∈S ∧ d∈S ∧ (G.induce S).Connected ∧ ∀ w∈S, w≠a ∧ ¬G.Adj w a := by
    obtain ⟨S,hb,hd,hc,ha⟩ := e
    exact ⟨S,hb,hd,hc,fun w hw => not_or.mp (ha w hw)⟩
  refine ⟨x,y,z,?_,cvt _ _ _ s,cvt _ _ _ t,cvt _ _ _ u⟩
  intro v hv
  have h : LongHoleTurn.High G v := by rcases hv with rfl|rfl|rfl <;> assumption
  obtain ⟨d,g,a⟩ := h
  exact ⟨d,g,a.imp And.left And.left⟩

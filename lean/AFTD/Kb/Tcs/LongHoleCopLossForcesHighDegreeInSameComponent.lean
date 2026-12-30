import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.LongHoleCopBoundOfDegreeAndCommonNeighbors
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_loss_forces_high_degree_in_same_component

Topic: graphs   Node: 292a83df7bd4

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be at least three. In a finite connected simple graph G with decidable adjacency and no induced cycle of length at least c+4, take an induced path f of m+1 vertices, numbered 0 through m, with m<c. Put c cops at positions C with cop i at vertex i of f for i from 0 through m. The remaining positions are unrestricted. Suppose the cops cannot force capture of a robber at r, with the cops to move. Then some connected vertex set S containing r avoids the path and all its neighbors, and contains a vertex x of degree at least c+2 with the following property. There is an induced cycle g of length c+3 in cyclic order from 0 through c+2. Either x is vertex 1 of g and the c cops cannot force capture at x from cycle sites 3 through c+2, or x is outside g, adjacent on g to just 0 and 1, and for some 0<j<c the c cops cannot force capture at x from cycle sites 2 through c+2 except site j+2. Both placements have one cop per indicated site, with the cops to move.
-/

namespace LongHoleLocal
open LongHoleRoom LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c m : ℕ} {r u b : V}
set_option maxHeartbeats 1200000

def hold (c m : ℕ) (p : ℕ → V) (i : Fin c) := p (min i.val m)

def quiet (G : SimpleGraph V) (c m : ℕ) (p : ℕ → V) (r : V) :=
  ¬CopsCanWinFrom G c (hold c m p) r

theorem quietAdvance {n : ℕ} {q : ℕ → V} (nc : n < c)
    (l : quiet G c m p r) (mv : ∀ i : Fin c, near G (hold c m p i) (hold c n q i)) :
    ∃ y, near G y r ∧ y ∈ safe G q n ∧ quiet G c n q y := by
  obtain ⟨y,adj,loss⟩ : ∃ y, near G y r ∧ ¬CopsCanWinFrom G c (hold c n q) y := by
    by_contra! win
    exact l (.step _ _ (hold c n q) (fun i => (mv i).imp_left Eq.symm)
      (fun z e => win z (e.imp_right SimpleGraph.Adj.symm)))
  refine ⟨y,adj,?_,loss⟩
  intro i hi hit
  apply loss
  apply Op606Rotation.covered_win
  refine ⟨⟨i,by omega⟩,flip ?_⟩
  change near G y (q (min i n))
  rwa [min_eq_left hi]

theorem dropLast (h : Path G p (m+1)) (sub : S ⊆ safe G p (m+1))
    (cl : HolePacking.sealed G (safe G p (m+1)) S) (hr : r∈S)
    (l : quiet G c (m+1) p r)
    (no : ¬∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p (m+1)) ∧ ∀ i, i≤ m → ¬near G b (p i)) :
    HolePacking.sealed G (safe G p m) S ∧ ∃ y∈S, quiet G c m p y := by
  have clNext : HolePacking.sealed G (safe G p m) S := by
    intro x hx y hy xy
    refine cl x hx y ?_ xy
    intro i hi hit
    by_cases small : i ≤ m
    · exact hy i small hit
    rw [show i = m+1 by omega] at hit
    have edge := hit.resolve_left (fun eq => sub hx (m+1) le_rfl (.inr (eq ▸ xy)))
    exact no ⟨y,x,hx,xy.symm,edge,hy⟩
  refine ⟨clNext,?_⟩
  by_cases mc : m < c
  · have mv (i : Fin c) : near G (hold c (m+1) p i) (hold c m p i) := by
      unfold hold
      exact LongHoleRoom.move h.walk _ _ (by omega) (by omega)
    obtain ⟨y,adj,hy,loss⟩ := quietAdvance mc l mv
    exact ⟨y,adj.elim (fun eq => eq.symm ▸ hr) (fun a => clNext r hr y hy a.symm),loss⟩
  have same : hold c (m+1) p = hold c m p := by
    funext i
    unfold hold
    rw [min_eq_left (by omega : i.val ≤ m+1),min_eq_left (by omega : i.val ≤ m)]
  refine ⟨r,hr,?_⟩
  unfold quiet at l ⊢
  rwa [same] at l

theorem extendLast [Fintype V] (mc : m+1<c) (h : Path G p m) (sub : S ⊆ safe G p m)
    (cl : HolePacking.sealed G (safe G p m) S) (hr : r∈S) (l : quiet G c m p r)
    (hu : u∈S) (bu : G.Adj b u) (be : G.Adj b (p m))
    (off : ∀ i, i< m → ¬near G b (p i)) :
    ∃ q T y, Path G q (m+1) ∧ T ⊆ S ∧ Set.ncard T < S.ncard ∧ T ⊆ safe G q (m+1) ∧
      HolePacking.sealed G (safe G q (m+1)) T ∧ y∈T ∧ quiet G c (m+1) q y := by
  let q (i : ℕ) := if i ≤ m then p i else b
  have old (i : ℕ) (hi : i ≤ m) : q i = p i := if_pos hi
  have last (i : ℕ) (hi : m < i) : q i = b := if_neg (not_le.mpr hi)
  have edge (i) (hi : i < m+1) : G.Adj (q i) (q (i+1)) := by
    by_cases small : i < m
    · rw [old _ small.le,old _ small]
      exact h.edge _ small
    rw [show i=m by omega,old _ le_rfl,last _ (by omega)]
    exact be.symm
  have path : Path G q (m+1) := by
    refine ⟨?_,edge,?_⟩
    · intro i
      by_cases small : i < m+1
      · exact .inr (edge i small)
      rw [last i (by omega),last (i+1) (by omega)]
      exact .inl rfl
    intro i j ij bj
    rw [old i (by omega)]
    by_cases small : j ≤ m
    · rw [old _ small]
      exact h.far i j ij small
    rw [last _ (by omega)]
    exact fun e => off i (by omega) (flip e)
  have mv (i : Fin c) : near G (hold c m p i) (hold c (m+1) q i) := by
    unfold hold
    rw [← old (min i.val m) (min_le_right _ _)]
    exact LongHoleRoom.move path.walk _ _ (by omega) (by omega)
  obtain ⟨y,adj,hy,loss⟩ := quietAdvance mc l mv
  have smaller : safe G q (m+1) ⊆ safe G p m := by
    intro v hv i hi
    rw [← old i hi]
    exact hv _ (by omega)
  let T := S ∩ safe G q (m+1)
  have clNext : HolePacking.sealed G (safe G q (m+1)) T := by
    intro v hv w hw vw
    exact ⟨cl v hv.1 w (smaller hw) vw,hw⟩
  have ys : y ∈ S :=
    adj.elim (fun eq => eq.symm ▸ hr) (fun a => cl r hr y (smaller hy) a.symm)
  have strict : T.ncard < S.ncard := by
    by_contra! lb
    have eq : T=S := Set.eq_of_subset_of_ncard_le Set.inter_subset_left lb
    have ut : u ∈ T := eq.symm ▸ hu
    apply ut.2 (m+1) le_rfl
    rw [last _ (by omega)]
    exact .inr bu.symm
  exact ⟨q,T,y,path,Set.inter_subset_left,strict,Set.inter_subset_right,clNext,⟨ys,hy⟩,loss⟩

end LongHoleLocal

namespace LongHoleLocal
open LongHoleRoom LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V} {c j : ℕ} {a b r : V}
set_option maxHeartbeats 1800000

theorem fullHigh [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (w : line G p)
    (h' : Path G (front a p) c) (ar : G.Adj a r)
    (prior : ∀ i, i<c → ¬near G r (p i)) (l : bad G p r c c) (no : block G p c a r) :
    c+2 ≤ G.degree r ∧ Active G c r := by
  have ap : G.Adj a (p 0) := h'.edge 0 (by omega)
  have privateAt (k : ℕ) (kj : k<c) :
    ∃ y, G.Adj y r ∧ G.Adj y (p k) ∧ ¬near G y a ∧
      ∀ i, i<c → i≠k → ¬near G y (p i) := by
    let D := LongHoleRoom.roster c (k+1) (front a p)
    have zero : D ⟨0,by omega⟩=a := by simp [D,LongHoleRoom.roster,pos,front]
    have mv (i : Fin c) : near G (LongHoleRoom.roster c c p i) (D i) := by
      have eq (n) : front a p (n+1)=p n := rfl
      rw [LongHoleRoom.roster,← eq]
      apply move h'.walk <;> unfold pos <;> split_ifs <;> omega
    obtain ⟨y,e,loss,free⟩ := answer (by omega) l mv (by rw [zero]; exact ar)
    have clear : ¬near G y a := by rw [← zero]; exact free _
    have miss (i) (hi : i<c) (ne : i≠k) : ¬near G y (p i) := by
      obtain ⟨t,ht⟩ : ∃ t : Fin c, pos (k+1) t.val=i+1 := by
        rcases lt_or_gt_of_ne ne with a|a
        · exact ⟨⟨i+1,by omega⟩,if_pos (by dsimp; omega)⟩
        exact ⟨⟨i,hi⟩,if_neg (by dsimp; omega)⟩
      have t' := free t
      unfold D LongHoleRoom.roster at t'
      rw [ht] at t'
      exact t'
    refine ⟨y,e,?_,clear,miss⟩
    have meet : near G y (p k) := by
      by_contra noedge
      apply no (k+1) (by omega) y e _ loss
      rintro (_|i) hi
      · exact clear
      by_cases eq : i=k
      · subst i; exact noedge
      exact miss i (by omega) eq
    apply meet.resolve_left
    intro eq
    by_cases z : k=0
    · subst k; exact clear (.inr (eq.symm ▸ ap.symm))
    have m := miss (k-1) (by omega) (by omega)
    apply m
    rw [eq]
    exact flip (by simpa [Nat.sub_add_cancel (by omega : 1≤k)] using w (k-1))
  constructor
  · have eq (i : Fin c) : LongHoleRoom.roster c c p i=p i.val := by simp [LongHoleRoom.roster,pos,i.isLt]
    choose u ur uc ua rest using fun i : Fin c => privateAt i.val i.isLt
    have inj : Function.Injective u := by
      intro i j e
      by_contra ne
      exact rest i j.val j.isLt (fun t => ne (Fin.ext t.symm)) (.inr (e.symm ▸ uc j))
    exact LongHoleRoom.count pc l ar (by rw [eq]; exact ap) u inj
      (fun i e => ua i (.inl e)) ur (fun i => by rw [eq]; exact uc i)
  have far (i) (li : 1 ≤ i) (hi : i≤c) : ¬near G r (front a p i) := by
    obtain _|i := i
    · omega
    exact prior i hi
  have path : Path G (front r (front a p)) (c+1) := by
    rcases h'.push (x:=r) (show G.Adj r (front a p 0) from ar.symm) (by omega : 0<c) far with u|⟨i,lt,le,_⟩
    · exact u
    omega
  obtain ⟨u,wr,wc,wa,free⟩ := privateAt (c-1) (by omega)
  have last : G.Adj u (front r (front a p) (c+1)) := by
    rw [show c+1=c-1+1+1 by omega]
    exact wc
  have skip (i) (li : 1 ≤ i) (hi : i<c+1) : ¬near G u (front r (front a p) i) := by
    obtain _|(_|i) := i
    · omega
    · exact wa
    exact free i (by omega) (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=u)
    (show G.Adj u (front r (front a p) 0) from wr) (by omega) le_rfl last skip
  refine ⟨f,.inl ⟨(hf ⟨1,by omega⟩).symm,?_⟩⟩
  have eq : (fun i : Fin c => f ⟨i.val+3,by omega⟩) = LongHoleRoom.roster c c p := by
    funext i
    rw [hf,LongHoleRoom.roster,pos,if_pos i.isLt]
    rfl
  rw [eq]
  exact l

theorem twoHigh [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (room : Room G p S c) (ga : gate G p c a) (ar : G.Adj a r)
    (gb : gate G (back p c) c b) (br : G.Adj b r)
    (hr : r∈S) (ab : G.Adj a b) (l : bad G p r c j) (jc : j < c)
    (left : block G p c a r) (right : block G (back p c) c b r) (pj : 0<j) :
    c+2 ≤ G.degree r ∧ Active G c r := by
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
  have z : LongHoleRoom.roster c j p ⟨0,by omega⟩=p 0 := by simp [LongHoleRoom.roster,pos,show 0<j by omega]
  have bound := LongHoleRoom.count pc l ar (by rw [z]; exact ga.1) w inj wa wr wc
  exact ⟨bound, capActive pc room.path ga gb ar br ab (room.outside hr) l pj jc⟩

end LongHoleLocal

namespace LongHoleLocal
open LongHoleRoom LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S D : Set V}
  {c m j : ℕ} {a b r u : V}
set_option maxHeartbeats 2000000

def live (G : SimpleGraph V) (c m : ℕ) (p : ℕ → V) (r : V) : Prop :=
  (m < c ∧ quiet G c m p r) ∨ (m=c ∧ ∃ j ≤ c, bad G p r c j)

def mark (G : SimpleGraph V) (c m : ℕ) (S : Set V) : Prop :=
  ∃ p r, Room G p S m ∧ r ∈ S ∧ live G c m p r

def least (G : SimpleGraph V) (c m : ℕ) (S : Set V) : Prop :=
  ∀ T n, T ⊆ S → mark G c n T → S.ncard ≤ T.ncard ∧ (T = S → m ≤ n)

theorem reduce [Fintype V] (ex : mark G c m D) :
    ∃ S n, S ⊆ D ∧ least G c n S ∧ (G.induce S).Connected ∧ mark G c n S := by
  classical
  let P (k : ℕ) := ∃ S n, S ⊆ D ∧ mark G c n S ∧ Set.ncard S=k
  have hp : ∃ k, P k := ⟨_,D,m,Set.Subset.rfl,ex,rfl⟩
  let Q (n : ℕ) := ∃ S, S ⊆ D ∧ mark G c n S ∧ Set.ncard S=Nat.find hp
  have hq : ∃ n, Q n := by
    obtain ⟨S,n,hs⟩ := Nat.find_spec hp
    exact ⟨n,S,hs⟩
  obtain ⟨S,sd,h,n⟩ := Nat.find_spec hq
  have small : least G c (Nat.find hq) S := by
    intro T i ts e
    refine ⟨n.le.trans (Nat.find_min' hp ⟨T,i,ts.trans sd,e,rfl⟩),?_⟩
    rintro rfl
    exact Nat.find_min' hq ⟨_,sd,e,n⟩
  refine ⟨S,_,sd,small,?_,h⟩
  obtain ⟨p,r,room,hr,l⟩ := h
  obtain ⟨T,rt,sub,cl,conn⟩ := HolePacking.region hr G
  have room' : Room G p T (Nat.find hq) := ⟨room.path,sub.trans room.outside,
    fun u hu z hz uz => cl u hu z (room.closed _ (sub hu) _ hz uz) uz⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (small T _ sub ⟨p,r,room',rt,l⟩).1
  rwa [← eq]

theorem trivialGate (conn : G.Connected) (room : Room G p S 0) (hr : r∈S) :
    ∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p 0) := by
  obtain ⟨q⟩ := conn r (p 0)
  by_contra no
  have inside (i : ℕ) : q.getVert i ∈ S := by
    induction i with
    | zero => rwa [q.getVert_zero]
    | succ i ih =>
      rcases HolePacking.stride q i with eq | e
      · exact eq ▸ ih
      apply room.closed _ ih _ _ e
      intro j hj hit
      rw [show j=0 by omega] at hit
      exact no ⟨_,_,ih,e.symm,hit.resolve_left (fun eq => room.outside ih _ le_rfl (.inr (by rw [eq] at e; exact e)))⟩
  have endAt := inside q.length
  rw [q.getVert_of_length_le le_rfl] at endAt
  exact room.outside endAt _ le_rfl (.inl rfl)

theorem ordinary (l : bad G p r c c) : quiet G c c p r := by
  have eq : hold c c p = LongHoleRoom.roster c c p := by
    funext i
    simp [hold,LongHoleRoom.roster,pos,i.isLt,min_eq_left i.isLt.le]
  unfold quiet
  rwa [eq]

theorem terminal (conn : G.Connected) (sm : least G c m S) (room : Room G p S m)
    (hr : r∈S) (l : live G c m p r) :
    ∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p m) ∧ ∀ i, i< m → ¬near G b (p i) := by
  cases m with
  | zero =>
    obtain ⟨b,u,h,e,v⟩ := trivialGate conn room hr
    exact ⟨b,u,h,e,v,fun i hi => by omega⟩
  | succ m =>
    by_contra no
    have ng : ¬∃ b u, u∈S ∧ G.Adj b u ∧ G.Adj b (p (m+1)) ∧ ∀ i, i≤ m → ¬near G b (p i) :=
      fun ⟨_,_,h,a,e,k⟩ => no ⟨_,_,h,a,e,fun i hi => k i (by omega)⟩
    obtain ⟨x,hx,bad',mc⟩ : ∃ x∈S, quiet G c (m+1) p x ∧ m+1 ≤ c := by
      rcases l with ⟨mc,t⟩ | ⟨eq,j,jc,t⟩
      · exact ⟨r,hr,t,mc.le⟩
      subst c
      obtain ⟨x,e,w,miss⟩ := align room.path.walk (le_refl (m+1)) t
      refine ⟨x,?_,ordinary w,le_rfl⟩
      rcases e with eq|adj
      · exact eq.symm ▸ hr
      apply room.closed _ hr _ _ adj.symm
      intro i hi hit
      by_cases eq : i=m+1
      · subst i
        exact ng ⟨_,_,hr,adj,hit.resolve_left (fun e =>
          room.outside hr _ le_rfl (.inr (e ▸ adj.symm))),fun i a => miss i (by omega) (by omega)⟩
      exact miss _ hi eq hit
    obtain ⟨cl,y,hy,t⟩ := dropLast room.path room.outside room.closed hx bad' ng
    have short : Room G p S m := ⟨⟨room.path.walk,
      fun i hi => room.path.edge _ (by omega),fun i j a b => room.path.far i j a (by omega)⟩,
      fun _ h i hi => room.outside h i (by omega),cl⟩
    have le := (sm S m Set.Subset.rfl ⟨p,y,short,hy,.inl ⟨by omega,t⟩⟩).2 rfl
    omega

variable [Fintype V] [DecidableRel G.Adj]

def localLow (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) (S : Set V) :=
  ∀ r ∈ S, ¬(c+2 ≤ G.degree r ∧ Active G c r)

def shield (G : SimpleGraph V) (c : ℕ) (S : Set V) (a : V) (p : ℕ → V) : Prop :=
  ∀ r ∈ S, r ∈ safe G (front a p) c → ∀ j ≤ c, ¬bad G (front a p) r c j

theorem forbid (sm : least G c m S) (h : Path G (front a p) c)
    (hu : u∈S) (au : G.Adj a u)
    (cl : HolePacking.sealed G (safe G (front a p) c) S) : shield G c S a p := by
  intro r hr out j jc l
  let T := S ∩ safe G (front a p) c
  have room : Room G (front a p) T c :=
    ⟨h,Set.inter_subset_right,fun x hx z hz xz => ⟨cl _ hx.1 _ hz xz,hz⟩⟩
  have same : T=S := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (sm T c Set.inter_subset_left ⟨_,_,room,⟨hr,out⟩,.inr ⟨rfl,_,jc,l⟩⟩).1
  have mem : u∈T := same.symm ▸ hu
  exact mem.2 0 (by omega) (.inr au.symm)

theorem insideBlock (cl : HolePacking.sealed G (safe G (front a p) c) S)
    (sh : shield G c S a p) (hr : r∈S) : block G p c a r :=
  fun j hj y e hy => sh _ (cl _ hr _ hy e.symm) hy j hj

theorem noEnd (pc : 3 ≤ c) (low : localLow G c S) (w : line G p)
    (h : Path G (front a p) c) (cl : HolePacking.sealed G (safe G (front a p) c) S)
    (sh : shield G c S a p) (hr : r∈S)
    (off : ∀ i, i<c → ¬near G r (p i)) (l : bad G p r c c) : False := by
  have hit : near G r a := by
    by_contra no
    have out : r∈safe G (front a p) c := by
      rintro (_|i) hi
      · exact no
      exact off i hi
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    apply sh _ hr out 0 (by omega)
    unfold bad
    rw [eq]
    exact l
  have ar : G.Adj a r := (hit.resolve_left (fun eq =>
    off 0 (by omega) (.inr (eq.symm ▸ (show G.Adj a (p 0) from h.edge 0 (by omega)))))).symm
  exact low _ hr (fullHigh pc w h ar off l (insideBlock cl sh hr))

theorem shortEnd (pc : 3 ≤ c) (low : localLow G c S) (mc : m+1=c)
    (sm : least G c m S) (room : Room G p S m) (hr : r∈S)
    (l : quiet G c m p r) (hu : u∈S) (bu : G.Adj b u) (be : G.Adj b (p m))
    (off : ∀ i, i< m → ¬near G b (p i)) : False := by
  subst c
  let q := back p m
  have rev := reverseRoom room
  have edge : G.Adj b (q 0) := by simpa only [q,back,Nat.sub_zero] using be
  have path : Path G (front b q) (m+1) := by
    rcases rev.path.push edge (by omega : 0< m) (fun i li hi => off (m-i) (by omega)) with
      h|⟨i,lt,le,_⟩
    · exact h
    omega
  have cl : HolePacking.sealed G (safe G (front b q) (m+1)) S :=
    fun x hx z hz xz => rev.closed _ hx _ (fun i hi => hz (i+1) (by omega)) xz
  apply noEnd pc low rev.path.walk path cl (forbid sm path hu bu cl) hr
    (fun i hi => rev.outside hr i (by omega))
  intro win
  have t := Op606Triangle.reindex (Fin.revPerm (n:=m+1)) win
  have eq : (fun i : Fin (m+1) => LongHoleRoom.roster (m+1) (m+1) q (Fin.revPerm i)) = hold (m+1) m p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_pos (Fin.revPerm i).isLt]
    simp only [q,hold,back,Fin.revPerm_apply,Fin.val_rev]
    apply congrArg p
    omega
  rw [eq] at t
  exact l t

theorem protect (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (sm : least G c c S) (room : Room G p S c) (conn : (G.induce S).Connected)
    (hu : u∈S) (ga : gate G p c a) (au : G.Adj a u) :
    HolePacking.sealed G (safe G (front a p) c) S ∧ shield G c S a p := by
  suffices cl : HolePacking.sealed G (safe G (front a p) c) S from
    ⟨cl,forbid sm (extendPath pc room.path ga) hu au cl⟩
  intro v hv z hz vz
  apply room.closed v hv z _ vz
  have off (i) (hi : i<c) : ¬near G z (p i) := hz (i+1) hi
  intro i hi hit
  by_cases eq : i=c
  · subst i
    have bc := hit.resolve_left (fun e => room.outside hv c le_rfl (.inr (e ▸ vz)))
    exact hz 0 (by omega) (.inr (cross pc hh room.path ga hu au room.outside conn hv vz bc off).symm)
  exact off i (by omega) hit

theorem opposite (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (low : localLow G c S) (sm : least G c c S) (room : Room G p S c)
    (conn : (G.induce S).Connected) (hu : u∈S) (ga : gate G p c a) (au : G.Adj a u)
    (hr : r∈S) (l : bad G p r c j) :
    j ≠ c ∧ ∃ b, G.Adj b r ∧ G.Adj b (p c) ∧ ∀ i, i<c → ¬near G b (p i) := by
  obtain ⟨cl,sh⟩ := protect pc hh sm room conn hu ga au
  have stop (v : V) (hv : v∈S) := noEnd pc low room.path.walk
    (extendPath pc room.path ga) cl sh hv (fun i hi => room.outside hv i hi.le)
  refine ⟨fun eq => stop r hr (eq ▸ l),?_⟩
  obtain ⟨y,e,t,free⟩ := align room.path.walk (le_refl c) l
  have short (i) (hi : i<c) : ¬near G y (p i) := free i hi.le (by omega)
  have out : y∉S := fun hy => stop y hy t
  have yr := e.resolve_left (fun eq => out (eq.symm ▸ hr))
  refine ⟨y,yr,?_,short⟩
  by_contra miss
  apply out
  apply room.closed _ hr _ _ yr.symm
  intro i hi hit
  by_cases eq : i=c
  · subst i
    exact miss (hit.resolve_left (fun d => room.outside hr c le_rfl (.inr (d ▸ yr.symm))))
  exact short _ (by omega) hit

theorem endGate (be : G.Adj b (p c)) (off : ∀ i, i<c → ¬near G b (p i)) :
    gate G (back p c) c b :=
  ⟨by simpa only [back,Nat.sub_zero] using be, fun i li _ => off (c-i) (by omega)⟩

theorem longEnd (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (low : localLow G c S) (sm : least G c c S) (room : Room G p S c)
    (conn : (G.induce S).Connected) (hu : u∈S) (bu : G.Adj b u)
    (be : G.Adj b (p c)) (off : ∀ i, i<c → ¬near G b (p i))
    (hr : r∈S) (jc : j≤c) (l : bad G p r c j) : False := by
  have rev := reverseRoom room
  obtain ⟨pj,a,ar,ae,af⟩ := opposite pc hh low sm rev conn hu (endGate be off) bu hr (reverseBad l jc)
  have ga : gate G p c a := by
    refine ⟨by simpa only [back,Nat.sub_self] using ae,?_⟩
    intro i li hi
    have h := af (c-i) (by omega)
    rwa [back,show c-(c-i)=i by omega] at h
  obtain ⟨lt,x,xr,xe,xf⟩ := opposite pc hh low sm room conn hr ga ar hr l
  have gx := endGate xe xf
  have ax := cross pc hh room.path ga hr ar room.outside conn hr xr.symm xe xf
  obtain ⟨cl,sh⟩ := protect pc hh sm room conn hr ga ar
  obtain ⟨cr,sr⟩ := protect pc hh sm rev conn hr gx xr
  exact low _ hr (twoHigh pc room ga ar gx xr hr ax l (by omega)
    (insideBlock cl sh hr) (insideBlock cr sr hr) (by omega))

theorem extract (conn : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (e : mark G c m D) : ∃ x∈D, c+2 ≤ G.degree x ∧ Active G c x := by
  by_contra no
  obtain ⟨S,n,sd,sm,hc,p,r,room,hr,l⟩ := reduce e
  have low : localLow G c S := fun x hx h => no ⟨x,sd hx,h⟩
  obtain ⟨b,u,hu,bu,be,off⟩ := terminal conn sm room hr l
  rcases l with ⟨nc,w⟩ | ⟨eq,j,jc,w⟩
  · rcases eq_or_lt_of_le (show n+1≤c by omega) with eq | lt
    · exact shortEnd pc low eq sm room hr w hu bu be off
    obtain ⟨q,T,y,h,sub,lt',out,cl,hy,t⟩ :=
      extendLast lt room.path room.outside room.closed hr w hu bu be off
    exact Nat.not_le_of_lt lt' (sm T (n+1) sub ⟨q,y,⟨h,out,cl⟩,hy,.inl ⟨lt,t⟩⟩).1
  subst n
  exact longEnd pc hh low sm room hc hu bu be off hr jc w

theorem settle (hc : G.Connected) (mc : m<c) (cl : HolePacking.sealed G (safe G p m) S)
    (hr : r∈S) (C : Fin c → V) (onPath : ∀ i : Fin c, i.val ≤ m → C i=p i.val)
    (l : ¬CopsCanWinFrom G c C r) : ∃ y∈S, quiet G c m p y := by
  classical
  let B := hold c m p
  let q (i : Fin c) := Classical.choice (hc (C i) (B i))
  let post (k : ℕ) (i : Fin c) := if i.val ≤ m then C i else (q i).getVert k
  have mv (k : ℕ) (i) : near G (post k i) (post (k+1) i) := by
    unfold post
    split
    · exact .inl rfl
    exact HolePacking.stride _ _
  have run (k : ℕ) : ∃ x∈S, ¬CopsCanWinFrom G c (post k) x := by
    induction k with
    | zero =>
      have eq : post 0=C := by funext i; simp [post,q]
      rw [eq]
      exact ⟨_,hr,l⟩
    | succ k ih =>
      obtain ⟨x,hx,t⟩ := ih
      obtain ⟨y,e,u⟩ : ∃ y, near G x y ∧ ¬CopsCanWinFrom G c (post (k+1)) y := by
        by_contra! win
        exact t (.step _ _ _ (fun i => (mv k i).imp_left Eq.symm)
          (fun z e => win z (e.imp_left Eq.symm)))
      refine ⟨y,?_,u⟩
      rcases e with eq|a
      · exact eq ▸ hx
      apply cl _ hx _ _ a
      intro i hi hit
      apply u
      apply Op606Rotation.covered_win
      let j : Fin c := ⟨i,by omega⟩
      refine ⟨j,?_⟩
      rw [show post (k+1) j=p i from (if_pos hi).trans (onPath j hi)]
      exact flip hit
  let k := ∑ i, (q i).length
  have eq : post k=B := by
    funext i
    unfold post
    split
    next h => simp [B,hold,onPath i h,min_eq_left h]
    exact (q i).getVert_of_length_le (Finset.single_le_sum (f:=fun j => (q j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have e := run k
  rw [eq] at e
  exact e

theorem fromPath (f : SimpleGraph.pathGraph (m+1) ↪g G) :
    ∃ p : ℕ → V, Path G p m ∧ ∀ i : Fin (m+1), p i.val=f i := by
  let q (i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩
  let p (i : ℕ) := f (q i)
  have edge (i) (hi : i< m) : G.Adj (p i) (p (i+1)) := by
    simp only [p,f.map_rel_iff,SimpleGraph.pathGraph_adj,q]
    omega
  refine ⟨p,⟨?_,edge,?_⟩,fun i => congrArg f (Fin.ext (min_eq_left (by omega)))⟩
  · intro i
    by_cases lt : i< m
    · exact .inr (edge i lt)
    exact .inl (congrArg f (Fin.ext (by dsimp [q]; omega)))
  intro i j ij jm
  simp only [p,near,f.injective.eq_iff,f.map_rel_iff,SimpleGraph.pathGraph_adj,Fin.ext_iff,q]
  omega

end LongHoleLocal

theorem long_hole_cop_loss_forces_high_degree_in_same_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (m : ℕ) (mc : m<c)
    (f : SimpleGraph.pathGraph (m+1) ↪g G) (C : Fin c → V)
    (onPath : ∀ i : Fin c, ∀ h : i.val ≤ m, C i=f ⟨i.val,by omega⟩)
    (r : V) (l : ¬CopsCanWinFrom G c C r) :
    ∃ (S : Set V) (x : V), r∈S ∧ x∈S ∧ (G.induce S).Connected ∧
      (∀ y∈S, ∀ i, y ≠ f i ∧ ¬G.Adj y (f i)) ∧
      c+2 ≤ G.degree x ∧ ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
        (x = g ⟨1,by omega⟩ ∧
          ¬CopsCanWinFrom G c (fun i => g ⟨i.val+3,by omega⟩) x) ∨
        ((∀ i, x ≠ g i ∧ (G.Adj x (g i) ↔ i.val=0 ∨ i.val=1)) ∧
          ∃ j : ℕ, 0<j ∧ j<c ∧ ¬CopsCanWinFrom G c
            (fun i => g ⟨(if i.val < j then i.val else i.val+1)+2,by split <;> omega⟩) x) := by
  obtain ⟨p,h,eq⟩ := LongHoleLocal.fromPath f
  have here (i : Fin c) (hi : i.val ≤ m) : C i = p i.val :=
    (onPath i hi).trans (eq ⟨i.val,by omega⟩).symm
  have free : r∈LongHoleRoom.safe G p m := by
    intro i hi hit
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨i,by omega⟩,?_⟩
    rw [here _ hi]
    exact LongHoleTrace.flip hit
  obtain ⟨S,hr,out,cl,conn⟩ := HolePacking.region free G
  obtain ⟨y,hy,t⟩ := LongHoleLocal.settle hc mc cl hr C here l
  have e : LongHoleLocal.mark G c m S := ⟨p,y,⟨h,out,cl⟩,hy,.inl ⟨mc,t⟩⟩
  obtain ⟨x,hx,u⟩ := LongHoleLocal.extract hc pc hh e
  refine ⟨S,x,hr,hx,conn,?_,u⟩
  intro v hv i
  rw [← eq i]
  exact not_or.mp (out hv i.val (by omega))

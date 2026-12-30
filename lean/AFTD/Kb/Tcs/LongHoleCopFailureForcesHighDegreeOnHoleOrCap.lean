import AFTD.Prelude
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
# long_hole_cop_failure_forces_high_degree_on_hole_or_cap

Topic: graphs   Node: 3181381f4152

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be a natural number at least three, and G a finite connected simple graph with decidable adjacency, having no induced cycle of length at least c+4. Suppose c cops have no winning strategy on G. There is a vertex r of degree at least c+2, and an induced cycle of length c+3 labeled 0 through c+2 in cyclic order, such that one of the following holds. Either r is vertex 1 of the cycle and the c cops cannot force capture of a robber at r from the consecutive sites 3 through c+2 with the cops to move, or r lies outside the cycle and its only cycle neighbors are 0 and 1. In this second case there is an integer j with 0<j<c for which the c cops cannot force capture of a robber at r, with the cops to move, from cycle sites 2 through c+2 except site j+2. In each placement there is one cop on each indicated site.
-/

namespace LongHoleRoom
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V} {c : ℕ} {a b r u : V}
set_option maxHeartbeats 1800000

def safe (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) : Set V := {x | ∀ i, i ≤ c → ¬near G x (p i)}
def gate (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (a : V) :=
  G.Adj a (p 0) ∧ ∀ i, 1 ≤ i → i ≤ c → ¬near G a (p i)

theorem addNeighbor (conn : (G.induce S).Connected) (hr : r ∈ S) (e : G.Adj a r) :
    (G.induce (insert a S)).Connected := by
  have sub : S ⊆ insert a S := Set.subset_insert _ _
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r,sub hr⟩,?_⟩
  rintro ⟨v,hv⟩
  rcases Set.mem_insert_iff.mp hv with eq|inside
  · subst v
    have adj : (G.induce (insert a S)).Adj ⟨r,sub hr⟩ ⟨a,hv⟩ := e.symm
    exact adj.reachable
  exact (conn ⟨r,hr⟩ ⟨v,inside⟩).map (G.induceHomOfLE sub).toHom

theorem cross (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Path G p c)
    (ha : gate G p c a) (hr : r ∈ S) (e : G.Adj a r) (hs : S ⊆ safe G p c)
    (conn : (G.induce S).Connected) (hu : u∈S) (ub : G.Adj u b) (bc : G.Adj b (p c))
    (off : ∀ i, i<c → ¬near G b (p i)) : G.Adj a b := by
  classical
  by_contra miss
  let T := insert a (insert b S)
  let H := G.induce T
  let A : T := ⟨a,Set.mem_insert _ _⟩
  let B : T := ⟨b,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  have hc : H.Connected :=
    addNeighbor (addNeighbor conn hu ub.symm) (Set.mem_insert_of_mem b hr) e
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist B A
  have len : 2 ≤ q.length := by
    by_contra short
    by_cases z : q.length = 0
    · have eq := q.getVert_of_length_le (show q.length ≤ 0 by omega)
      rw [q.getVert_zero] at eq
      have ba : b = a := congrArg Subtype.val eq
      exact off 0 (by omega) (.inr (ba.symm ▸ ha.1))
    have step := q.adj_getVert_succ (show 0 < q.length by omega)
    rw [q.getVert_zero,q.getVert_of_length_le (by omega)] at step
    have ba : G.Adj b a := step
    exact miss ba.symm
  have apart (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ q.length) :
      ¬near G (q.getVert i).val (q.getVert j).val := by
    intro hit
    have edge : near H (q.getVert i) (q.getVert j) :=
      hit.elim (fun eq => .inl (Subtype.ext eq)) (fun a => .inr a)
    have m := HolePacking.mild edge B
    have di := (HolePacking.geo hc q hq i (by omega)).1
    have dj := (HolePacking.geo hc q hq j bj).1
    omega
  have between (i j : ℕ) (ic : i ≤ c) (bj : j ≤ q.length)
      (lo : i = c → 0 < j) (hi : i = 0 → j < q.length) :
      ¬near G (p i) (q.getVert j).val := by
    intro hit
    have pos := (HolePacking.geo hc q hq j bj).1
    have mem : (q.getVert j).val ∈ insert a (insert b S) := (q.getVert j).property
    rcases Set.mem_insert_iff.mp mem with eq|rest
    · have endAt : q.getVert j = A := Subtype.ext eq
      rw [endAt,← hq] at pos
      have nz : i ≠ 0 := fun t => (ne_of_lt (hi t)) pos.symm
      rw [eq] at hit
      exact ha.2 i (by omega) ic (flip hit)
    rcases Set.mem_insert_iff.mp rest with eq|inside
    · have startAt : q.getVert j = B := Subtype.ext eq
      rw [startAt,SimpleGraph.dist_self] at pos
      have ne : i ≠ c := fun t => (ne_of_lt (lo t)) pos
      rw [eq] at hit
      exact off i (by omega) (flip hit)
    exact hs inside i ic (flip hit)
  let w (i : ℕ) := if i ≤ c then p i else (q.getVert (i-(c+1))).val
  have left (i : ℕ) (ic : i ≤ c) : w i = p i := if_pos ic
  have right (i : ℕ) (ci : c < i) : w i = (q.getVert (i-(c+1))).val :=
    if_neg (not_le.mpr ci)
  have walk : line G w := by
    intro i
    rcases lt_trichotomy i c with lt|eq|gt
    · rw [left _ lt.le,left _ (by omega)]
      exact h.walk _
    · subst i
      rw [left _ le_rfl,right _ (by omega),Nat.sub_self,q.getVert_zero]
      exact .inr bc.symm
    rw [right _ gt,right _ (by omega),show i+1-(c+1) = i-(c+1)+1 by omega]
    exact (HolePacking.stride q (i-(c+1))).elim
      (fun eq => .inl (congrArg Subtype.val eq)) (fun a => .inr a)
  have wrap : near G (w 0) (w (0+(c+1+q.length))) := by
    rw [Nat.zero_add,left _ (by omega),right _ (by omega),
      show c+1+q.length-(c+1) = q.length by omega,q.getVert_of_length_le le_rfl]
    exact .inr ha.1.symm
  have clean (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ c+1+q.length)
      (gap : j < i+(c+1+q.length)) : ¬near G (w (0+i)) (w (0+j)) := by
    rw [Nat.zero_add,Nat.zero_add]
    by_cases small : j ≤ c
    · rw [left _ (by omega),left _ small]
      exact h.far _ _ ij small
    rw [right j (by omega)]
    by_cases front : i ≤ c
    · rw [left _ front]
      exact between _ _ front (by omega) (by intro; omega) (by intro; omega)
    rw [right _ (by omega)]
    exact apart _ _ (by omega) (by omega)
  obtain ⟨f,_⟩ := LongHoleTrace.close (a:=0) (g:=c+1+q.length) walk (by omega) wrap clean
  exact hh ⟨c+1+q.length+1,by omega,by omega,⟨f⟩⟩

end LongHoleRoom

namespace LongHoleRoom
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {a r : V}

theorem count [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) {C : Fin c → V}
    (l : ¬CopsCanWinFrom G c C r) (ar : G.Adj a r) (ac : G.Adj a (C ⟨0,by omega⟩))
    (w : Fin c → V) (inj : Function.Injective w) (free : ∀ i, w i ≠ a)
    (wr : ∀ i, G.Adj (w i) r) (wc : ∀ i, G.Adj (w i) (C i)) :
    c+2 ≤ G.degree r := by
  classical
  let B (i : Fin c) := if i.val = 1 then w i else C i
  have mv (i) : near G (C i) (B i) := by
    unfold B
    split
    · exact .inr (wc i).symm
    exact .inl rfl
  have danger : ∃ i, G.Adj (B i) r := by
    refine ⟨⟨1,by omega⟩,?_⟩
    unfold B
    rw [if_pos rfl]
    exact wr _
  obtain ⟨x,xr,_,safe⟩ := LongHoleHistory.reply l mv danger
  have xa : x ≠ a := by
    intro eq
    apply safe ⟨0,by omega⟩
    unfold B
    rw [eq,if_neg (by dsimp; omega)]
    exact .inr ac
  let S := Finset.univ.image w
  have sub : S ⊆ G.neighborFinset r := by
    intro y mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact (G.mem_neighborFinset _ _).mpr (wr i).symm
  have out : a ∉ S := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
    exact free i eq
  have fresh : x ∉ insert a S := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp mem).resolve_left xa)
    apply safe i
    rw [← eq]
    unfold B
    split
    · exact .inl rfl
    exact .inr (wc i)
  have b := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr xr.symm)
    (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr ar.symm) sub))
  rw [G.card_neighborFinset_eq_degree,Finset.card_insert_of_notMem fresh,
    Finset.card_insert_of_notMem out] at b
  simp [S,Finset.card_image_of_injective _ inj] at b
  omega

end LongHoleRoom

namespace LongHoleRoom
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V} {c k j : ℕ} {a b r x : V}
set_option maxHeartbeats 1800000

def pos (j i : ℕ) := if i < j then i else i+1

def roster (c j : ℕ) (p : ℕ → V) (i : Fin c) := p (pos j i.val)

def bad (G : SimpleGraph V) (p : ℕ → V) (r : V) (c j : ℕ) :=
  ¬CopsCanWinFrom G c (roster c j p) r

structure Room (G : SimpleGraph V) (p : ℕ → V) (S : Set V) (c : ℕ) : Prop where
  path : Path G p c
  outside : S ⊆ safe G p c
  closed : HolePacking.sealed G (safe G p c) S

def entry (G : SimpleGraph V) (c : ℕ) (S : Set V) :=
  ∃ p a r j, Room G p S c ∧ gate G p c a ∧ G.Adj a r ∧ r∈S ∧ j≤c ∧ bad G p r c j

def Active (G : SimpleGraph V) (c : ℕ) (r : V) : Prop :=
  ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
    (r = f ⟨1,by omega⟩ ∧
      ¬CopsCanWinFrom G c (fun i => f ⟨i.val+3,by omega⟩) r) ∨
    ((∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1)) ∧
      ∃ j : ℕ, 0<j ∧ j<c ∧ ¬CopsCanWinFrom G c
        (fun i => f ⟨(if i.val < j then i.val else i.val+1)+2,by split <;> omega⟩) r)

def low (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) :=
  ∀ v, Active G c v → G.degree v ≤ c+1

def block (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (a r : V) :=
  ∀ j ≤ c, ∀ y, G.Adj y r → y ∈ safe G (front a p) c → ¬bad G (front a p) y c j

theorem move (w : line G p) (i j : ℕ) (l : i ≤ j+1) (u : j ≤ i+1) : near G (p i) (p j) := by
  rcases lt_trichotomy i j with e|e|e
  · rw [show j=i+1 by omega]
    exact w _
  · exact .inl (congrArg p e)
  rw [show i=j+1 by omega]
  exact flip (w _)

theorem align (w : line G p) {j' : ℕ} (hj' : j' ≤ c) (l : bad G p r c j) :
    ∃ x, near G x r ∧ bad G p x c j' ∧ ∀ i, i ≤ c → i ≠ j' → ¬near G x (p i) := by
  let D := roster c j' p
  have mv (i : Fin c) : near G (roster c j p i) (D i) := by
    apply move w <;> unfold pos <;> split_ifs <;> omega
  obtain ⟨y,adj,loss⟩ : ∃ y, near G y r ∧ ¬CopsCanWinFrom G c D y := by
    by_contra! win
    exact l (.step _ _ D (fun i => (mv i).imp_left Eq.symm)
      (fun z e => win z (e.imp_right SimpleGraph.Adj.symm)))
  refine ⟨y,adj,loss,?_⟩
  intro i hi ne hit
  apply loss
  obtain ⟨t,ht⟩ : ∃ t : Fin c, pos j' t.val=i := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨⟨i,by omega⟩,if_pos a⟩
    refine ⟨⟨i-1,by omega⟩,?_⟩
    simp only [pos]; split <;> omega
  apply Op606Rotation.covered_win
  refine ⟨t,flip ?_⟩
  rwa [show D t=p i from congrArg p ht]

theorem extendPath (pc : 3 ≤ c) (h : Path G p c) (ga : gate G p c a) :
    Path G (front a p) c := by
  refine ⟨frontLine ga.1 h.walk,?_,?_⟩
  · rintro (_|i) hi
    · exact ga.1
    exact h.edge i (by omega)
  rintro (_|i) (_|t) hi ht
  · omega
  · exact ga.2 t (by omega) (by omega)
  · omega
  exact h.far i t (by omega) (by omega)

theorem force (pc : 3 ≤ c) (h : Path G p c) (ga : gate G p c a) (ar : G.Adj a r)
    (l : bad G p r c j) (jc : j ≤ c) (no : block G p c a r) (k : ℕ) (kj : k<j) :
    ∃ y, G.Adj y r ∧ G.Adj y (p k) ∧ ¬near G y a ∧
      ∀ i, i<c → i≠k → ¬near G y (p i) := by
  let D := roster c (k+1) (front a p)
  have zero : D ⟨0,by omega⟩=a := by simp [D,roster,pos,front]
  have mv (i : Fin c) : near G (roster c j p i) (D i) := by
    have eq (n) : front a p (n+1)=p n := rfl
    rw [roster,← eq]
    apply move (frontLine ga.1 h.walk) <;> unfold pos <;> split_ifs <;> omega
  obtain ⟨y,e,loss,free⟩ := answer (by omega) l mv (by rw [zero]; exact ar)
  have clear : ¬near G y a := by rw [← zero]; exact free _
  have miss (i) (hi : i<c) (ne : i≠k) : ¬near G y (p i) := by
    obtain ⟨t,ht⟩ : ∃ t : Fin c, pos (k+1) t.val=i+1 := by
      rcases lt_or_gt_of_ne ne with a|a
      · exact ⟨⟨i+1,by omega⟩,if_pos (by dsimp; omega)⟩
      exact ⟨⟨i,hi⟩,if_neg (by dsimp; omega)⟩
    have t' := free t
    unfold D roster at t'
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
  · subst k; exact clear (.inr (eq.symm ▸ ga.1.symm))
  have m := miss (k-1) (by omega) (by omega)
  apply m
  rw [eq]
  exact flip (by simpa [Nat.sub_add_cancel (by omega : 1≤k)] using h.walk (k-1))

theorem fullActive (pc : 3 ≤ c) (h : Path G p c) (ga : gate G p c a) (ar : G.Adj a r)
    (prior : ∀ i, i<c → ¬near G r (p i)) (l : bad G p r c c) (no : block G p c a r) :
    Active G c r := by
  have h' := extendPath pc h ga
  have far (i) (li : 1 ≤ i) (hi : i≤c) : ¬near G r (front a p i) := by
    obtain _|i := i
    · omega
    exact prior i hi
  have path : Path G (front r (front a p)) (c+1) := by
    rcases h'.push (x:=r) (show G.Adj r (front a p 0) from ar.symm) (by omega : 0<c) far with u|⟨i,lt,le,_⟩
    · exact u
    omega
  obtain ⟨w,wr,wc,wa,free⟩ := force pc h ga ar l le_rfl no (c-1) (by omega)
  have last : G.Adj w (front r (front a p) (c+1)) := by
    rw [show c+1=c-1+1+1 by omega]
    exact wc
  have skip (i) (li : 1 ≤ i) (hi : i<c+1) : ¬near G w (front r (front a p) i) := by
    obtain _|(_|i) := i
    · omega
    · exact wa
    exact free i (by omega) (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=w)
    (show G.Adj w (front r (front a p) 0) from wr) (by omega) le_rfl last skip
  refine ⟨f,.inl ⟨(hf ⟨1,by omega⟩).symm,?_⟩⟩
  have eq : (fun i : Fin c => f ⟨i.val+3,by omega⟩) = roster c c p := by
    funext i
    rw [hf,roster,pos,if_pos i.isLt]
    rfl
  rw [eq]
  exact l

theorem fullCount [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (hd : low G c) (h : Path G p c) (ga : gate G p c a) (ar : G.Adj a r)
    (prior : ∀ i, i<c → ¬near G r (p i)) (l : bad G p r c c) (no : block G p c a r) : False := by
  have eq (i : Fin c) : roster c c p i=p i.val := by simp [roster,pos,i.isLt]
  choose w wr wc wa rest using fun i : Fin c => force pc h ga ar l le_rfl no i.val i.isLt
  have inj : Function.Injective w := by
    intro i j e
    by_contra ne
    exact rest i j.val j.isLt (fun t => ne (Fin.ext t.symm)) (.inr (e.symm ▸ wc j))
  have bound := count pc l ar (by rw [eq]; exact ga.1) w inj
    (fun i e => wa i (.inl e)) wr (fun i => by rw [eq]; exact wc i)
  exact Nat.not_lt_of_ge (hd r (fullActive pc h ga ar prior l no)) bound

theorem block_of_min [Fintype V] (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (m : ∀ T, entry G c T → S.ncard ≤ T.ncard) (room : Room G p S c)
    (conn : (G.induce S).Connected) (hr : r∈S) (ga : gate G p c a) (ar : G.Adj a r) :
    block G p c a r := by
  classical
  let D := safe G (front a p) c
  have sealed (u : V) (hu : u∈S) (z : V) (hz : z∈D) (uz : G.Adj u z) : z∈S := by
    apply room.closed u hu z _ uz
    have off (i) (hi : i<c) : ¬near G z (p i) := hz (i+1) hi
    intro i hi hit
    by_cases eq : i=c
    · subst i
      have bc := hit.resolve_left (fun e => room.outside hu c le_rfl (.inr (e ▸ uz)))
      exact hz 0 (by omega) (.inr (cross pc hh room.path ga hr ar room.outside conn hu uz bc off).symm)
    exact off i (by omega) hit
  intro j hj y yr hy l
  let T := S ∩ D
  have room' : Room G (front a p) T c :=
    ⟨extendPath pc room.path ga,Set.inter_subset_right,fun u hu z hz uz => ⟨sealed u hu.1 z hz uz,hz⟩⟩
  have gr : gate G (front a p) c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) li ui
    · omega
    exact room.outside hr i (by omega)
  have e : entry G c T := ⟨_,_,_,_,room',gr,yr.symm,⟨sealed r hr y hy yr.symm,hy⟩,hj,l⟩
  have eq : T=S := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (m T e)
  have mem : r∈T := eq.symm ▸ hr
  exact mem.2 0 (by omega) (.inr ar.symm)

def back (p : ℕ → V) (c i : ℕ) := p (c-i)

theorem reverseRoom (room : Room G p S c) : Room G (back p c) S c := by
  have eq : safe G (back p c) c = safe G p c := by
    ext z
    constructor
    · intro h i hi
      have t := h (c-i) (by omega)
      rwa [back,show c-(c-i)=i by omega] at t
    exact fun h i _ => h (c-i) (by omega)
  refine ⟨?_,by rw [eq]; exact room.outside,by rw [eq]; exact room.closed⟩
  refine ⟨fun i => move room.path.walk _ _ (by omega) (by omega),?_,?_⟩
  · intro i hi
    unfold back
    rw [show c-i=c-(i+1)+1 by omega]
    exact (room.path.edge _ (by omega)).symm
  exact fun i l il lc hit => room.path.far (c-l) (c-i) (by omega) (by omega) (flip hit)

theorem reverseBad (l : bad G p r c j) (jc : j ≤ c) :
    bad G (back p c) r c (c-j) := by
  intro win
  have t := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
  have eq : (fun i : Fin c => roster c (c-j) (back p c) (Fin.revPerm i)) = roster c j p := by
    funext i
    apply congrArg p
    simp only [Fin.revPerm_apply,Fin.val_rev,pos]
    split_ifs <;> omega
  rw [eq] at t
  exact l t

theorem rear [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hd : low G c) (m : ∀ T, entry G c T → S.ncard ≤ T.ncard) (room : Room G p S c)
    (conn : (G.induce S).Connected) (hr : r∈S) (ga : gate G p c a) (ar : G.Adj a r)
    (l : bad G p r c j) : ∃ b, gate G (back p c) c b ∧ G.Adj b r := by
  obtain ⟨y,e,t,free⟩ := align room.path.walk (le_refl c) l
  have short (i) (li : i<c) : ¬near G y (p i) := free i li.le (by omega)
  have na : near G y a := by
    by_contra no
    have s : y ∈ safe G (front a p) c := by
      rintro (_|i) hi
      · exact no
      exact short i hi
    have ey := e.resolve_left (fun eq => no (.inr (eq.symm ▸ ar.symm)))
    apply block_of_min pc hh m room conn hr ga ar 0 (by omega) y ey s
    have eq : roster c 0 (front a p) = roster c c p := by
      funext i
      unfold roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    unfold bad
    rw [eq]
    exact t
  have ay : G.Adj a y := (na.resolve_left (fun eq =>
    short 0 (by omega) (.inr (eq.symm ▸ ga.1)))).symm
  by_cases ey : G.Adj y (p c)
  · refine ⟨y,⟨?_,?_⟩,e.resolve_left (fun eq => room.outside hr c le_rfl (.inr (eq ▸ ey)))⟩
    · simpa only [back,Nat.sub_zero] using ey
    exact fun i li _ => short (c-i) (by omega)
  have ys : y∈S := by
    rcases e with eq|er
    · exact eq.symm ▸ hr
    apply room.closed r hr y _ er.symm
    intro i hi
    by_cases eq : i=c
    · subst i
      exact fun u => ey (u.resolve_left (fun d => room.outside hr c le_rfl (.inr (d ▸ er.symm))))
    exact short i (by omega)
  exact (fullCount pc hd room.path ga ay short t (block_of_min pc hh m room conn ys ga ay)).elim

theorem capActive (pc : 3 ≤ c) (h : Path G p c) (ga : gate G p c a)
    (gb : gate G (back p c) c b) (ar : G.Adj a r) (br : G.Adj b r) (ab : G.Adj a b)
    (hr : r ∈ safe G p c) (l : bad G p r c j) (pj : 0<j) (jc : j<c) :
    Active G c r := by
  have off (i) (li : i<c) : ¬near G b (p i) := by
    have t := gb.2 (c-i) (by omega) (by omega)
    rwa [back,show c-(c-i)=i by omega] at t
  have path : Path G (front a p) (c+1) := by
    rcases h.push ga.1 (by omega : 0<c) ga.2 with u|⟨i,lt,le,_⟩
    · exact u
    omega
  have last : G.Adj b (front a p (c+1)) := by
    change G.Adj b (p c)
    simpa only [back,Nat.sub_zero] using gb.1
  have miss (i) (li : 1 ≤ i) (hi : i<c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact off i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from ab.symm)
    (by omega) le_rfl last miss
  refine ⟨f,.inr ⟨?_,j,pj,jc,?_⟩⟩
  · intro i
    rw [hf]
    obtain ⟨_|(_|i),lim⟩ := i
    · exact ⟨br.ne.symm,iff_of_true br.symm (.inl rfl)⟩
    · exact ⟨ar.ne.symm,iff_of_true ar.symm (.inr rfl)⟩
    have m := hr i (by omega)
    exact ⟨fun eq => m (.inl eq),iff_of_false (fun e => m (.inr e)) (by dsimp; omega)⟩
  · have eq : (fun i : Fin c => f ⟨(if i.val < j then i.val else i.val+1)+2,by split <;> omega⟩)
        = roster c j p := by
      funext i
      rw [hf]
      rfl
    rw [eq]
    exact l

theorem twoCount [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (hd : low G c) (room : Room G p S c) (ga : gate G p c a) (ar : G.Adj a r)
    (gb : gate G (back p c) c b) (br : G.Adj b r)
    (hr : r∈S) (ab : G.Adj a b) (l : bad G p r c j) (jc : j < c)
    (left : block G p c a r) (right : block G (back p c) c b r) : False := by
  have rev := reverseBad l jc.le
  have revRoom := reverseRoom room
  by_cases jz : j=0
  · subst j
    rw [Nat.sub_zero] at rev
    exact fullCount pc hd revRoom.path gb br (fun i li => revRoom.outside hr i li.le) rev right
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
  have z : roster c j p ⟨0,by omega⟩=p 0 := by simp [roster,pos,show 0<j by omega]
  have bound := count pc l ar (by rw [z]; exact ga.1) w inj wa wr wc
  exact Nat.not_lt_of_ge (hd r (capActive pc room.path ga gb ar br ab (room.outside hr) l (by omega) jc)) bound

theorem finish [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hd : low G c)
    (start : ∃ S, entry G c S) : False := by
  classical
  let Q (n : ℕ) := ∃ S, entry G c S ∧ S.ncard = n
  have ex : ∃ n, Q n := by
    obtain ⟨T,h⟩ := start
    exact ⟨_,T,h,rfl⟩
  obtain ⟨D,⟨p,a,r,j,room,ga,ar,hr,jc,l⟩,n⟩ := Nat.find_spec ex
  obtain ⟨S,rs,sub,cl,conn⟩ := HolePacking.region hr G
  have room' : Room G p S c := ⟨room.path,sub.trans room.outside,
    fun u hu z hz uz => cl u hu z (room.closed u (sub hu) z hz uz) uz⟩
  have m (T) (e : entry G c T) : S.ncard ≤ T.ncard :=
    (Set.ncard_le_ncard sub).trans (n.le.trans (Nat.find_min' ex ⟨T,e,rfl⟩))
  have left := block_of_min pc hh m room' conn rs ga ar
  rcases eq_or_lt_of_le jc with eq|lt
  · subst j
    exact fullCount pc hd room'.path ga ar (fun i li => room'.outside rs i li.le) l left
  obtain ⟨b,gb,br⟩ := rear pc hh hd m room' conn rs ga ar l
  have right := block_of_min pc hh m (reverseRoom room') conn rs gb br
  have ab := cross pc hh room'.path ga rs ar room'.outside conn rs br.symm
    (show G.Adj b (p c) by simpa only [back,Nat.sub_zero] using gb.1)
    (fun i li => by
      have h := gb.2 (c-i) (by omega) (by omega)
      rwa [back,show c-(c-i)=i by omega] at h)
  exact twoCount pc hd room' ga ar gb br rs ab l lt left right

theorem start [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (hd : low G c)
    (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (l : ¬CopsCanWinFrom G c (fun i => f ⟨2+i.val,by omega⟩) (f ⟨0,by omega⟩)) :
    ∃ S, entry G c S := by
  classical
  let p (i : ℕ) := f ⟨2+min i c,by omega⟩
  let a := f ⟨1,by omega⟩
  let r := f ⟨0,by omega⟩
  have edge (i : ℕ) (hi : i<c) : G.Adj (p i) (p (i+1)) := by
    simp only [p,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
    omega
  have h : Path G p c := by
    refine ⟨?_,edge,?_⟩
    · intro i
      by_cases lt : i<c
      · exact .inr (edge i lt)
      left
      unfold p
      apply congrArg f
      apply Fin.ext
      dsimp
      omega
    intro i k ik kc
    simp only [p,near,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
    omega
  have ga : gate G p c a := by
    refine ⟨?_,?_⟩
    · simp only [a,p,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
      omega
    intro i li hi
    simp only [a,p,near,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
    omega
  have ar : G.Adj a r := (f.map_rel_iff).mpr ((Op606Canonical.cycle_nat _ _).mpr (.inr (.inl rfl)))
  have l' : bad G p r c c := by
    have eq : roster c c p = fun i => f ⟨2+i.val,by omega⟩ := by
      funext i
      simp only [roster,pos,if_pos i.isLt,p,min_eq_left i.isLt.le]
    unfold bad
    rw [eq]
    exact l
  by_contra no
  have prior (i) (hi : i<c) : ¬near G r (p i) := by
    simp only [r,p,near,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
    omega
  apply fullCount pc hd h ga ar prior l'
  intro j hj y yr hy ly
  have gr : gate G (front a p) c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) li ui
    · omega
    change ¬near G r (p i)
    simp only [r,p,near,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
    omega
  exact no ⟨_,_,_,_,_,⟨extendPath pc h ga,Set.Subset.rfl,fun _ _ _ d _ => d⟩,
    gr,yr.symm,hy,hj,ly⟩

end LongHoleRoom

theorem long_hole_cop_failure_forces_high_degree_on_hole_or_cap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    ∃ r, c+2 ≤ G.degree r ∧ ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
        (r = f ⟨1,by omega⟩ ∧
          ¬CopsCanWinFrom G c (fun i => f ⟨i.val+3,by omega⟩) r) ∨
        ((∀ i, r ≠ f i ∧ (G.Adj r (f i) ↔ i.val=0 ∨ i.val=1)) ∧
          ∃ j : ℕ, 0<j ∧ j<c ∧ ¬CopsCanWinFrom G c
            (fun i => f ⟨(if i.val < j then i.val else i.val+1)+2,by split <;> omega⟩) r) := by
  change ∃ r, c+2 ≤ G.degree r ∧ LongHoleRoom.Active G c r
  by_contra no
  have low : LongHoleRoom.low G c := by
    intro v h
    exact Nat.le_of_not_gt (fun b => no ⟨v,b,h⟩)
  obtain ⟨f,l,_⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh hl
  exact LongHoleRoom.finish pc hh low (LongHoleRoom.start pc low f l)

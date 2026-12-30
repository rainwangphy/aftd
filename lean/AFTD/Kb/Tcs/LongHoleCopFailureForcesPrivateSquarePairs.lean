import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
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
# long_hole_cop_failure_forces_private_square_pairs

Topic: graphs   Node: cb3d15f33874

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be at least three. Let G be a finite connected simple graph with decidable adjacency, no induced cycle of length at least c+4, and at most one induced four-cycle through any edge. In other words once an oriented edge is specified, the remaining two vertices of an induced square traversed from that edge are unique if they exist. Suppose c cops have no winning strategy on G. Then there is an induced path f on c vertices and a vertex r with degree at least 2c, outside the path with no path neighbor, such that the cops cannot force capture at r from one cop on each path vertex, with cops to move. For each path site i there are two distinct nonadjacent neighbors x,y of r outside the path, each adjacent on the path to exactly f(i).
-/

namespace LongHoleSquare
open LongHoleRoom LongHoleTrace LongHolePair LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c m j : ℕ} {a b d e r u v x y : V}
set_option maxHeartbeats 1800000

def square (G : SimpleGraph V) (r a b d : V) :=
  G.Adj r a ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d r ∧ ¬near G r b ∧ ¬near G a d

def simple (G : SimpleGraph V) :=
  ∀ r a b d x y, square G r a b d → square G r a x y → b=x ∧ d=y

theorem square.shift (h : square G r a b d) : square G a b d r := by
  obtain ⟨i,k,l,t,n,o⟩ := h
  exact ⟨k,l,t,i,o,fun e => n (flip e)⟩

end LongHoleSquare

namespace LongHoleSquare
open LongHoleTrace LongHolePair LongHoleRoom
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b r x : V}
set_option maxHeartbeats 1200000

private theorem prependArc {m : ℕ} (h : Path G p m) (adj : G.Adj x (p 0))
    (free : ∀ i, 1 ≤ i → i ≤ m → ¬near G x (p i)) : Path G (front x p) (m+1) := by
  refine ⟨frontLine adj h.walk,?_,?_⟩
  · rintro (_|i) hi
    · exact adj
    exact h.edge i (by omega)
  rintro (_|i) (_|j) ij bj
  · omega
  · exact free j (by omega) (by omega)
  · omega
  exact h.far i j (by omega) (by omega)

theorem obstruction (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Path G p c) (ga : gate G p c a) (be : G.Adj b (p c))
    (off : ∀ i, i< c → ¬near G b (p i)) (ab : G.Adj a b) (ar : G.Adj a r)
    (out : r∈safe G p c) (br : ¬near G b r) (xr : G.Adj x r) (xp : G.Adj x (p 1))
    (xa : ¬near G x a) (rest : ∀ i, i< c → i≠1 → ¬near G x (p i)) :
    G.Adj x b ∨ G.Adj x (p c) := by
  by_contra! miss
  have bx : ¬near G b x := by
    rintro (eq|e)
    · exact br (.inr (eq.symm ▸ xr))
    exact miss.1 e.symm
  have xc : ¬near G x (p c) := by
    rintro (eq|e)
    · exact out c le_rfl (.inr (eq ▸ xr.symm))
    exact miss.2 e
  let q (i : ℕ) := p (1+i)
  have stepX : Path G (front x q) (c-1+1) := by
    refine prependArc (h.drop 1) xp ?_
    intro i hi ic
    change ¬near G x (p (1+i))
    by_cases last : 1+i = c
    · rw [last]
      exact xc
    exact rest (1+i) (by omega) (by omega)
  have stepR : Path G (front r (front x q)) (c-1+1+1) := by
    refine prependArc stepX xr.symm ?_
    rintro (_|i) hi ic
    · omega
    exact out (1+i) (by omega)
  have stepA : Path G (front a (front r (front x q))) (c-1+1+1+1) := by
    refine prependArc stepR ar ?_
    rintro (_|(_|i)) hi ic
    · omega
    · exact fun hit => xa (flip hit)
    exact ga.2 (1+i) (by omega) (by omega)
  have last : G.Adj b (front a (front r (front x q)) (c-1+1+1+1)) := by
    change G.Adj b (p (1+(c-1)))
    rwa [show 1+(c-1) = c by omega]
  have clear (i : ℕ) (hi : 1 ≤ i) (ic : i < c-1+1+1+1) :
      ¬near G b (front a (front r (front x q)) i) := by
    match i with
    | 0 => omega
    | 1 => exact br
    | 2 => exact bx
    | j+3 => exact off (1+j) (by omega)
  obtain ⟨f,_⟩ := stepA.loop (b:=c-1+1+1+1) ab.symm (by omega) le_rfl last clear
  exact hh ⟨c-1+1+1+1+2,by omega,by omega,⟨f⟩⟩

end LongHoleSquare

namespace LongHoleSquare
open LongHoleTrace LongHolePair LongHoleRoom LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {r x : V}
set_option maxHeartbeats 1200000

theorem attack (pc : 3 ≤ c) (h : Path G p (c-1)) (l : bad G p r c c)
    (i : ℕ) (hi : i< c) (xr : G.Adj x r) (xi : G.Adj x (p i)) :
    ∃ y, G.Adj y r ∧ ¬near G y x ∧ (∀ k, k< c → k≠i → ¬near G y (p k)) ∧
      ∀ a : V, ∃ z, G.Adj z y ∧ ¬near G z r ∧ (∀ k, k< c-1 → ¬near G z (p k)) ∧
        bad G (front r (front a p)) z c 1 := by
  let B (k : Fin c) := if k.val=i then x else p k.val
  have mv (k : Fin c) : near G (LongHoleRoom.roster c c p k) (B k) := by
    simp only [LongHoleRoom.roster,pos,if_pos k.isLt,B]
    split
    · rename_i e; rw [e]; exact .inr xi.symm
    exact .inl rfl
  obtain ⟨y,yr,ly,sy⟩ := LongHoleHistory.reply l mv
    ⟨⟨i,hi⟩,by simpa [B] using xr⟩
  refine ⟨y,yr,by simpa [B] using sy ⟨i,hi⟩,?_,?_⟩
  · intro k hk ne
    simpa only [B,if_neg ne] using sy ⟨k,hk⟩
  intro a
  let f (k : Fin c) : Fin c :=
    ⟨if k.val=0 then i else if k.val≤ i then k.val-1 else k.val,by split_ifs <;> omega⟩
  have inj : Function.Injective f := by
    intro k t e
    have d := congrArg Fin.val e
    simp only [f] at d
    apply Fin.ext
    split_ifs at d <;> omega
  let e := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have loss : ¬CopsCanWinFrom G c (fun k => B (e k)) y := by
    intro win
    apply ly
    simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex e.symm win
  let D := LongHoleRoom.roster c 1 (front r (front a p))
  have first : D ⟨0,by omega⟩ = r := rfl
  have post (k : Fin c) (hk : k.val ≠ 0) : D k = p (k.val-1) := by
    simp only [D,LongHoleRoom.roster,pos,if_neg (by omega : ¬k.val<1)]
    rw [show k.val+1=k.val-1+2 by omega]
    rfl
  have step (k : Fin c) : near G (B (e k)) (D k) := by
    change near G (B (f k)) (D k)
    by_cases z : k.val=0
    · rw [show k = ⟨0,by omega⟩ from Fin.ext z,first]
      exact .inr (by simpa [B,f] using xr)
    rw [post k z]
    have ne : (f k).val≠i := by simp only [f,if_neg z]; split <;> omega
    unfold B
    rw [if_neg ne]
    simp only [f,if_neg z]
    apply move h.walk <;> split_ifs <;> omega
  obtain ⟨z,zy,lz,sz⟩ := LongHoleHistory.reply loss step
    ⟨⟨0,by omega⟩,by rw [first]; exact yr.symm⟩
  refine ⟨z,zy,by rw [← first]; exact sz _,?_,lz⟩
  intro k hk
  have t := sz ⟨k+1,by omega⟩
  rw [post ⟨k+1,by omega⟩ (by dsimp; omega)] at t
  exact t

end LongHoleSquare

namespace LongHoleSquare
open LongHoleTrace LongHolePair LongHoleRoom LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c : ℕ} {a r y : V}
set_option maxHeartbeats 1200000

theorem blank [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (sm : least G c (c-1) S) (room : Room G p S (c-1)) (hr : r∈S)
    (ga : gate G p (c-1) a) (ar : G.Adj a r) (yr : G.Adj y r)
    (out : y∈safe G p (c-1)) (ya : ¬near G y a)
    (s : ∃ z, G.Adj z y ∧ ¬near G z r ∧ (∀ i, i< c-1 → ¬near G z (p i)) ∧
      bad G (front r (front a p)) z c 1) : ∃ z, square G r a z y := by
  classical
  let q := front a p
  have path : Path G q c := by
    rcases room.path.push ga.1 (by omega : 0< c-1) ga.2 with h|⟨i,lt,le,_⟩
    · rwa [Nat.sub_add_cancel (by omega : 1≤ c)] at h
    omega
  have yt : y∈S ∩ safe G q c := by
    refine ⟨room.closed r hr y out yr.symm,?_⟩
    rintro (_|i) hi
    · exact ya
    exact out i (by omega)
  obtain ⟨U,yu,sub,cl,conn⟩ := HolePacking.region yt G
  have us : U ⊆ S := sub.trans Set.inter_subset_left
  have uq : Room G q U c := by
    refine ⟨path,sub.trans Set.inter_subset_right,?_⟩
    intro x hx v hv xv
    exact cl _ hx _ ⟨room.closed _ (us hx) _ (fun i hi => hv (i+1) (by omega)) xv,hv⟩ xv
  have small : least G c c U := by
    intro T n tu liveT
    have same : T=S := Set.eq_of_subset_of_ncard_le (tu.trans us)
      (sm T n (tu.trans us) liveT).1
    have ru : r∈U := tu (same.symm ▸ hr)
    exact (uq.outside ru 0 (by omega) (.inr ar.symm)).elim
  have gr : gate G q c r := by
    refine ⟨ar.symm,?_⟩
    rintro (_|i) li hi
    · omega
    exact room.outside hr i (by omega)
  obtain ⟨z,zy,zr,off,loss⟩ := s
  refine ⟨z,ar.symm,?_,zy,yr,fun h => zr (flip h),fun h => ya (flip h)⟩
  by_contra miss
  obtain ⟨sealed,shielded⟩ := protect pc hh small uq conn yu gr yr.symm
  apply insideBlock sealed shielded yu 1 (by omega) z zy _ loss
  rintro (_|(_|i)) hi
  · exact zr
  · change ¬near G z a
    rintro (eq|e)
    · exact zr (.inr (eq.symm ▸ ar))
    exact miss e.symm
  exact off i (by omega)

end LongHoleSquare

namespace LongHoleSquare
open LongHoleRoom LongHoleTrace LongHolePair LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c m j : ℕ} {a b d e r u v x y : V}
set_option maxHeartbeats 1800000

theorem square.reverse (h : square G r a b d) : square G r d b a := by
  obtain ⟨i,k,l,t,n,o⟩ := h
  exact ⟨t.symm,l.symm,k.symm,i.symm,n,fun e => o (flip e)⟩

theorem square.unique (h : square G r a b d) (simpG : simple G)
    (xa : G.Adj x a) (xd : G.Adj x d) (xb : ¬near G x b) : x=r :=
  (simpG _ _ _ _ _ _ (show square G a b d x from
    ⟨h.2.1,h.2.2.1,xd.symm,xa,h.2.2.2.2.2,fun e => xb (flip e)⟩) h.shift).2

variable [Fintype V] [DecidableRel G.Adj]

theorem gateStep (pc : 3 ≤ c) (sm : least G c c S) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (room : Room G p S c) (conn : (G.induce S).Connected)
    (ga : gate G p c a) (hu : u∈S) (au : G.Adj a u) (hr : r∈S)
    (l : bad G p r c c) : G.Adj a r := by
  obtain ⟨_,sh⟩ := protect pc hh sm room conn hu ga au
  by_contra miss
  have out : r∈safe G (front a p) c := by
    rintro (_|i) hi
    · change ¬near G r a
      rintro (eq|adj)
      · exact room.outside hr 0 (by omega) (.inr (eq.symm ▸ ga.1))
      exact miss adj.symm
    exact room.outside hr i (by omega)
  have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  apply sh _ hr out 0 (by omega)
  unfold bad
  rw [eq]
  exact l

theorem clash (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (simpG : simple G)
    (sm : least G c c S) (room : Room G p S c) (conn : (G.induce S).Connected)
    (hr : r∈S) (ga : gate G p c a) (ar : G.Adj a r)
    (hu : u∈S) (bu : G.Adj b u) (be : G.Adj b (p c)) (off : ∀ i, i< c → ¬near G b (p i))
    (l : bad G p r c j) (pj : 0< j) (jc : j≤ c) (enough : 1< j ∨ G.Adj b r) : False := by
  obtain ⟨cl,sh⟩ := protect pc hh sm room conn hr ga ar
  have forceAt := LongHoleRoom.force pc room.path ga ar l jc (insideBlock cl sh hr)
  obtain ⟨d,dr,dp,da,df⟩ := forceAt 0 pj
  have s : square G r a (p 0) d :=
    ⟨ar.symm,ga.1,dp.symm,dr,room.outside hr 0 (by omega),fun e => da (flip e)⟩
  have crossAt (v) (g : gate G p c v) (vr : G.Adj v r) : G.Adj v b :=
    cross pc hh room.path g hr vr room.outside conn hu bu.symm be off
  have ab := crossAt a ga ar
  have rb : r≠b := fun eq => room.outside hr c le_rfl (.inr (eq.symm ▸ be))
  have bd : ¬near G b d := by
    rintro (eq|e)
    · exact off 0 (by omega) (.inr (eq.symm ▸ dp))
    exact rb (s.unique simpG ab.symm e (off _ (by omega))).symm
  have dc : G.Adj d (p c) := by
    by_contra no
    apply bd
    right
    apply SimpleGraph.Adj.symm
    apply crossAt d _ dr
    refine ⟨dp,?_⟩
    intro i li hi hit
    by_cases eq : i=c
    · subst i
      exact no (hit.resolve_left (fun t => room.outside hr c le_rfl (.inr (t ▸ dr.symm))))
    exact df i (by omega) (by omega) hit
  have stop (v) (vr : G.Adj v r) (ve : G.Adj v (p c)) (vd : ¬near G v d) : False := by
    have q : square G r d (p c) v :=
      ⟨dr.symm,dc,ve.symm,vr,room.outside hr _ le_rfl,fun e => vd (flip e)⟩
    exact room.path.far 0 c (by omega) le_rfl (.inl (simpG _ _ _ _ _ _ s.reverse q).1)
  have br : ¬near G b r := fun e => stop b (e.resolve_left rb.symm) be bd
  obtain ⟨x,xr,xp,xa,xf⟩ := forceAt 1 (enough.resolve_right (fun e => br (.inr e)))
  rcases obstruction pc hh room.path ga be off ab ar (room.outside hr) br xr xp xa xf with xb|xc
  · have q : square G r a b x :=
      ⟨ar.symm,ab,xb.symm,xr,fun e => br (flip e),fun e => xa (flip e)⟩
    exact off 0 (by omega) (.inl (simpG _ _ _ _ _ _ q s).1)
  apply stop x xr xc
  rintro (eq|xd)
  · exact xf 0 (by omega) (by omega) (.inr (eq.symm ▸ dp))
  have q : square G (p 0) d x (p 1) :=
    ⟨dp.symm,xd.symm,xp,(room.path.edge 0 (by omega)).symm,
      fun e => xf _ (by omega) (by omega) (flip e),df 1 (by omega) (by omega)⟩
  exact xr.ne (simpG _ _ _ _ _ _ q s.shift.shift).1

theorem forcedRear (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (simpG : simple G) (sm : least G c c S) (room : Room G p S c)
    (conn : (G.induce S).Connected) (hu : u∈S) (ga : gate G p c a) (au : G.Adj a u)
    (hv : v∈S) (bv : G.Adj b v) (be : G.Adj b (p c)) (off : ∀ i, i< c → ¬near G b (p i))
    (hr : r∈S) (l : bad G p r c j) :
    j ≠ c ∧ ∃ b, G.Adj b r ∧ G.Adj b (p c) ∧ ∀ i, i< c → ¬near G b (p i) := by
  have stop (w : V) (hw : w∈S) (t : bad G p w c c) : False :=
    clash pc hh simpG sm room conn hw ga (gateStep pc sm hh room conn ga hu au hw t)
      hv bv be off t (by omega) le_rfl (.inl (by omega))
  refine ⟨fun eq => stop r hr (eq ▸ l),?_⟩
  obtain ⟨y,e,t,free⟩ := align room.path.walk (le_refl c) l
  have short (i) (hi : i< c) : ¬near G y (p i) := free i hi.le (by omega)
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

theorem wideImpossible (hc : G.Connected) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (simpG : simple G)
    (sm : least G c c S) (room : Room G p S c) (conn : (G.induce S).Connected)
    (hr : r∈S) (jc : j≤ c) (l : bad G p r c j) : False := by
  have rev := reverseRoom room
  have lr := reverseBad l jc
  obtain ⟨b,u,hu,bu,be,bf⟩ := terminal hc sm room hr (.inr ⟨rfl,j,jc,l⟩)
  obtain ⟨a,v,hv,av,ae,af⟩ := terminal hc sm rev hr (.inr ⟨rfl,_,by omega,lr⟩)
  have left (w) (e : G.Adj w (back p c c)) (f : ∀ i, i< c → ¬near G w (back p c i)) :
      gate G p c w := by
    refine ⟨by simpa only [back,Nat.sub_self] using e,?_⟩
    intro i li hi
    have h := f (c-i) (by omega)
    rwa [back,show c-(c-i)=i by omega] at h
  obtain ⟨_,y,yr,ye,yf⟩ :=
    forcedRear pc hh simpG sm room conn hv (left a ae af) av hu bu be bf hr l
  obtain ⟨pj,x,xr,xe,xf⟩ :=
    forcedRear pc hh simpG sm rev conn hu (endGate be bf) bu hv av ae af hr lr
  exact clash pc hh simpG sm room conn hr (left x xe xf) xr hr yr ye yf l
    (by omega) jc (.inr yr)

theorem postReply (pc : 3 ≤ c) (w : line G p)
    (h' : Path G (front a p) c) (ar : G.Adj a r)
    (prior : ∀ i, i< c → ¬near G r (p i)) (l : bad G p r c c) (no : block G p c a r)
    (k : ℕ) (kj : k< c) :
    ∃ y, G.Adj y r ∧ G.Adj y (p k) ∧ ¬near G y a ∧ bad G (front a p) y c (k+1) ∧
      ∀ i, i< c → i≠k → ¬near G y (p i) := by
    have ap : G.Adj a (p 0) := h'.edge 0 (by omega)
    let D := LongHoleRoom.roster c (k+1) (front a p)
    have zero : D ⟨0,by omega⟩=a := by simp [D,LongHoleRoom.roster,pos,front]
    have mv (i : Fin c) : near G (LongHoleRoom.roster c c p i) (D i) := by
      have eq (n) : front a p (n+1)=p n := rfl
      rw [LongHoleRoom.roster,← eq]
      apply move h'.walk <;> unfold pos <;> split_ifs <;> omega
    obtain ⟨y,e,loss,free⟩ := answer (by omega) l mv (by rw [zero]; exact ar)
    have clear : ¬near G y a := by rw [← zero]; exact free _
    have miss (i) (hi : i< c) (ne : i≠k) : ¬near G y (p i) := by
      obtain ⟨t,ht⟩ : ∃ t : Fin c, pos (k+1) t.val=i+1 := by
        rcases lt_or_gt_of_ne ne with a|a
        · exact ⟨⟨i+1,by omega⟩,if_pos (by dsimp; omega)⟩
        exact ⟨⟨i,hi⟩,if_neg (by dsimp; omega)⟩
      have t' := free t
      unfold D LongHoleRoom.roster at t'
      rw [ht] at t'
      exact t'
    refine ⟨y,e,?_,clear,loss,miss⟩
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
    exact flip (by simpa [Nat.sub_add_cancel (by omega : 1≤ k)] using w (k-1))
def bouquet (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (r : V) : Prop :=
  Path G p (c-1) ∧ bad G p r c c ∧ r ∈ safe G p (c-1) ∧
  ∀ i : Fin c, ∃ x y, square G r x (p i.val) y ∧
    ∀ k, k< c → k≠i.val → ¬near G x (p k) ∧ ¬near G y (p k)

theorem collect (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (simpG : simple G)
    (sm : least G c (c-1) S) (room : Room G p S (c-1))
    (hr : r∈S) (ga : gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u)
    (l : bad G p r c c) : bouquet G c p r := by
  have path : Path G (front a p) c := by
    rcases room.path.push ga.1 (by omega : 0< c-1) ga.2 with h|⟨i,lt,le,_⟩
    · rwa [Nat.sub_add_cancel (by omega : 1≤ c)] at h
    omega
  have cl : HolePacking.sealed G (safe G (front a p) c) S :=
    fun x hx z hz xz => room.closed _ hx _ (fun i hi => hz (i+1) (by omega)) xz
  have sh := forbid sm path hu au cl
  have miss (i) (hi : i< c) : ¬near G r (p i) := room.outside hr i (by omega)
  have ar : G.Adj a r := by
    by_contra no
    have out : r∈safe G (front a p) c := by
      rintro (_|i) hi
      · change ¬near G r a
        rintro (eq|e)
        · exact miss 0 (by omega) (.inr (eq.symm ▸ ga.1))
        exact no e.symm
      exact miss i hi
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    apply sh _ hr out 0 (by omega)
    unfold bad
    rw [eq]
    exact l
  have post := postReply pc room.path.walk path ar miss l (insideBlock cl sh hr)
  obtain ⟨d,dr,dp,da,_,df⟩ := post 0 (by omega)
  have gd : gate G p (c-1) d := ⟨dp,fun i u v => df i (by omega) (by omega)⟩
  have s : square G r a (p 0) d :=
    ⟨ar.symm,ga.1,dp.symm,dr,miss _ (by omega),fun e => da (flip e)⟩
  refine ⟨room.path,l,room.outside hr,?_⟩
  intro i
  obtain ⟨x,xr,xi,_,_,xf⟩ := post _ i.isLt
  obtain ⟨y,yr,yx,yf,t⟩ := attack pc room.path l _ i.isLt xr xi
  have yi : G.Adj y (p i.val) := by
    by_contra no
    have fs : y∈safe G p (c-1) := by
      intro k hk hit
      by_cases e : k=i.val
      · subst k
        exact no (hit.resolve_left (fun eq => miss _ i.isLt (.inr (eq ▸ yr.symm))))
      exact yf _ (by omega) e hit
    have see (v w : V) (gv : gate G p (c-1) v) (vr : G.Adj v r)
        (sq : square G r v (p 0) w) : G.Adj y v := by
      by_contra fail
      have clear : ¬near G y v := fun e => fail (e.resolve_left
        (fun eq => fs 0 (by omega) (.inr (eq.symm ▸ gv.1))))
      obtain ⟨z,zz⟩ := blank pc hh sm room hr gv vr yr fs clear (t v)
      exact fs 0 (by omega) (.inr ((simpG _ _ _ _ _ _ zz sq).2.symm ▸ sq.2.2.1.symm))
    exact yr.ne (s.unique simpG (see a d ga ar s) (see d a gd dr s.reverse) (fs 0 (by omega)))
  exact ⟨x,y,⟨xr.symm,xi,yi.symm,yr,miss _ i.isLt,fun e => yx (flip e)⟩,
    fun k hk ne => ⟨xf k hk ne,yf k hk ne⟩⟩

theorem tight {D : Set V} (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (simpG : simple G) (start : mark G c m D) :
    ∃ S p r, S ⊆ D ∧ (G.induce S).Connected ∧ least G c (c-1) S ∧
      Room G p S (c-1) ∧ r∈S ∧ bouquet G c p r := by
  obtain ⟨S,n,sd,sm,conn,p,r,room,hr,l⟩ := reduce start
  obtain ⟨b,u,hu,bu,be,off⟩ := terminal hc sm room hr l
  rcases l with ⟨nc,w⟩|⟨eq,j,jc,w⟩
  · by_cases lt : n+1< c
    · obtain ⟨v,T,y,hv,sub,lt',out,cl,hy,qy⟩ :=
        extendLast lt room.path room.outside room.closed hr w hu bu be off
      exact (Nat.not_le_of_lt lt' (sm T (n+1) sub
        ⟨v,y,⟨hv,out,cl⟩,hy,.inl ⟨lt,qy⟩⟩).1).elim
    have eq : n=c-1 := by omega
    subst n
    refine ⟨S,back p (c-1),r,sd,conn,sm,reverseRoom room,hr,collect pc hh simpG sm (reverseRoom room) hr
      (endGate be off) hu bu ?_⟩
    intro win
    have t := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
    have eq : (fun i : Fin c => LongHoleRoom.roster c c (back p (c-1)) (Fin.revPerm i)) =
        hold c (c-1) p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_pos (Fin.revPerm i).isLt]
      simp only [hold,back,Fin.revPerm_apply,Fin.val_rev]
      apply congrArg p
      omega
    rw [eq] at t
    exact w t
  subst n
  exact (wideImpossible hc pc hh simpG sm room conn hr jc w).elim

theorem makeBouquet (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (simpG : simple G) (hl : ¬HasCopWinStrategy G c) : ∃ p r, bouquet G c p r := by
  let x := hc.nonempty.some
  let q := fun (_ : ℕ) => x
  obtain ⟨z,t⟩ : ∃ z, ¬CopsCanWinFrom G c (hold c 0 q) z := by
    by_contra! win
    exact hl ⟨_,win⟩
  have free : z ∈ safe G q 0 := by
    intro i hi hit
    exact t (Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip hit⟩)
  have h : Path G q 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  have start : mark G c 0 (safe G q 0) :=
    ⟨q,z,⟨h,Set.Subset.rfl,fun _ _ _ e _ => e⟩,free,.inl ⟨by omega,t⟩⟩
  obtain ⟨_,p,r,_,_,_,_,_,e⟩ := tight hc pc hh simpG start
  exact ⟨p,r,e⟩

theorem pathEmbed (pc : 3 ≤ c) (h : Path G p (c-1)) :
    ∃ f : SimpleGraph.pathGraph c ↪g G, ∀ i, f i=p i.val := by
  let f (i : Fin c) := p i.val
  have up (i j : Fin c) (lt : i.val < j.val) :
      f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ i.val+1=j.val) := by
    by_cases eq : i.val+1=j.val
    · have e : G.Adj (f i) (f j) := by
        unfold f
        rw [← eq]
        exact h.edge _ (by omega)
      exact ⟨e.ne,iff_of_true e eq⟩
    have no := h.far i.val j.val (by omega) (by omega)
    exact ⟨fun e => no (.inl e),iff_of_false (fun e => no (.inr e)) eq⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact ((up _ _ lt).1 e).elim
    · exact Fin.ext eq
    exact ((up _ _ gt).1 e.symm).elim
  have rel (i j) : G.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph c).Adj i j := by
    rw [SimpleGraph.pathGraph_adj]
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (up _ _ lt).2.trans (by omega)
    · rw [Fin.ext eq]
      exact iff_of_false (G.loopless.irrefl _) (by omega)
    rw [G.adj_comm]
    exact (up _ _ gt).2.trans (by omega)
  exact ⟨{ toFun := f, inj' := inj, map_rel_iff' := by intros; apply rel },fun _ => rfl⟩

theorem many (h : bouquet G c p r) : 2*c ≤ G.degree r := by
  classical
  choose f g sq miss using h.2.2.2
  let t (i : Bool × Fin c) := if i.1 then f i.2 else g i.2
  have hr (i) : G.Adj r (t i) := by
    unfold t
    split
    · exact (sq _).1
    exact (sq _).2.2.2.1.symm
  have hp (i) : G.Adj (t i) (p i.2.val) := by
    unfold t
    split
    · exact (sq _).2.1
    exact (sq _).2.2.1.symm
  have inj : Function.Injective t := by
    intro i j e
    have same : i.2=j.2 := by
      by_contra ne
      have b := miss i.2 j.2.val j.2.isLt (fun h => ne (Fin.ext h.symm))
      have v : near G (t i) (p j.2.val) := .inr (e.symm ▸ hp j)
      unfold t at v
      split at v
      · exact b.1 v
      exact b.2 v
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    change i=j at same
    subst j
    have neq : f i ≠ g i := fun eq => (sq i).2.2.2.2.2 (.inl eq)
    cases a <;> cases b <;> simp [t,neq,Ne.symm neq] at e ⊢
  have sub : Finset.univ.image t ⊆ G.neighborFinset r := by
    intro v h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (G.mem_neighborFinset _ _).mpr (hr i)
  have k := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree, Finset.card_image_of_injective _ inj] at k
  simpa using k

end LongHoleSquare

theorem long_hole_cop_failure_forces_private_square_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (uniq : ∀ r a b d x y : V,
      (G.Adj r a ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d r ∧
        ¬(r=b ∨ G.Adj r b) ∧ ¬(a=d ∨ G.Adj a d)) →
      (G.Adj r a ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y r ∧
        ¬(r=x ∨ G.Adj r x) ∧ ¬(a=y ∨ G.Adj a y)) → b=x ∧ d=y)
    (hl : ¬HasCopWinStrategy G c) :
    ∃ (r : V) (f : SimpleGraph.pathGraph c ↪g G), 2*c ≤ G.degree r ∧
      ¬CopsCanWinFrom G c (fun i => f i) r ∧
      (∀ i, r ≠ f i ∧ ¬G.Adj r (f i)) ∧
      ∀ i, ∃ x y, x≠y ∧ ¬G.Adj x y ∧ G.Adj r x ∧ G.Adj r y ∧
        (∀ k, x ≠ f k ∧ y ≠ f k) ∧
        ∀ k, (G.Adj x (f k) ↔ k=i) ∧ (G.Adj y (f k) ↔ k=i) := by
  obtain ⟨p,r,h⟩ := LongHoleSquare.makeBouquet hc pc hh uniq hl
  obtain ⟨f,hf⟩ := LongHoleSquare.pathEmbed pc h.1
  have far (i : Fin c) : ¬LongHoleTrace.near G r (f i) := by
    rw [hf]
    exact h.2.2.1 _ (by omega)
  refine ⟨r,f,LongHoleSquare.many h,?_,fun i => not_or.mp (far i),?_⟩
  · have eq : (fun i => f i) = LongHoleRoom.roster c c p := by
      funext i
      simp only [hf,LongHoleRoom.roster,LongHoleRoom.pos,if_pos i.isLt]
    rw [eq]
    exact h.2.1
  intro i
  obtain ⟨x,y,⟨rx,xi,iy,yr,_,xy⟩,off⟩ := h.2.2.2 i
  refine ⟨x,y,(not_or.mp xy).1,(not_or.mp xy).2,rx,yr.symm,
    fun k => ⟨fun eq => far k (.inr (eq ▸ rx)),fun eq => far k (.inr (eq ▸ yr.symm))⟩,?_⟩
  intro k
  rw [hf]
  by_cases eq : k=i
  · subst k
    exact ⟨iff_of_true xi rfl,iff_of_true iy.symm rfl⟩
  have v := off k.val k.isLt (fun t => eq (Fin.ext t))
  exact ⟨iff_of_false (fun adj => v.1 (.inr adj)) eq,iff_of_false (fun adj => v.2 (.inr adj)) eq⟩

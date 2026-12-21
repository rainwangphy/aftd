import AFTD.Prelude
import AFTD.Kb.Tcs.P5FreeDomineeringPath
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleAntineighborhoodPreconnected
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# p5_free_two_cop_bound

Topic: graphs   Node: 3c1c494c8d60

Provenance: formalization of a published result. Source: Cops and robbers on P5-free graphs, arXiv:2301.13175, Theorem 1.1. Base case for OP-606, Conjecture 1.1 of arXiv:2610.36290.

Two cops have a winning strategy on every finite connected graph without an induced path on five vertices.
-/

namespace Op606Five
open SimpleGraph Op606Region
set_option maxHeartbeats 1400000
variable {V : Type*} {G : SimpleGraph V} {r u v x y z a b c d : V}

inductive Chain (G : SimpleGraph V) (r u v : V) : V → V → Prop where
  | start (uv : G.Adj u v) (ru : Gᶜ.Adj r u) (rv : Gᶜ.Adj r v) : Chain G r u v u v
  | rev {x y : V} (h : Chain G r u v x y) : Chain G r u v y x
  | next {x y z : V} (h : Chain G r u v x y) (yz : G.Adj y z) (xz : ¬G.Adj x z)
      (rz : Gᶜ.Adj r z) : Chain G r u v y z

def reach (G : SimpleGraph V) (r u v : V) : Set V := {x | ∃ y, Chain G r u v x y}

theorem Chain.sites (h : Chain G r u v x y) : G.Adj x y ∧ Gᶜ.Adj r x ∧ Gᶜ.Adj r y := by
  induction h with
  | start e g f => exact ⟨e,g,f⟩
  | rev _ ih => exact ⟨ih.1.symm,ih.2.2,ih.2.1⟩
  | next _ e _ g ih => exact ⟨e,ih.2.2,g⟩

theorem Chain.left (h : Chain G r u v x y) : x∈reach G r u v:=⟨y,h⟩
theorem Chain.right (h : Chain G r u v x y) : y∈reach G r u v:=h.rev.left

theorem Chain.root (h : Chain G r u v x y) : Chain G r u v u v := by
  induction h with
  | start e g f => exact .start e g f
  | rev _ ih => exact ih
  | next _ _ _ _ ih => exact ih

theorem spread {P : V → Prop}
    (agree : ∀ ⦃x y⦄, Chain G r u v x y → (P x ↔ P y))
    (hx : x∈reach G r u v) (hy : y∈reach G r u v) (px : P x) : P y := by
  have main {a b} (h : Chain G r u v a b) : (P u ↔ P a) ∧ (P u ↔ P b) := by
    induction h with
    | start e g f => exact ⟨Iff.rfl,agree (.start e g f)⟩
    | rev _ ih => exact ih.symm
    | next h e q t ih => exact ⟨ih.2,ih.2.trans (agree (.next h e q t))⟩
  exact (main hy.choose_spec).1.mp ((main hx.choose_spec).1.mpr px)

theorem outside (rz : Gᶜ.Adj r z) (hz : z∉reach G r u v)
    (hx : x∈reach G r u v) (hy : y∈reach G r u v) (zx : G.Adj z x) : G.Adj z y := by
  refine spread (P:=G.Adj z) ?_ hx hy zx
  intro a b h
  constructor
  · intro za
    by_contra no
    exact hz (h.rev.next za.symm (fun e => no e.symm) rz).right
  · intro zb
    by_contra no
    exact hz (h.next zb.symm (fun e => no e.symm) rz).right

def Ready (G : SimpleGraph V) (r x y : V) (S : Set V) : Prop :=
  ∃ u v, covers G x u ∧ covers G y v ∧ Chain G r u v u v ∧ S=reach G r u v

def Brief (G : SimpleGraph V) (r x y : V) : Prop :=
  G.Adj x y ∨ (∃ a, Gᶜ.Adj r a ∧ G.Adj x a ∧ G.Adj a y) ∨
    ∃ a b, Gᶜ.Adj r a ∧ Gᶜ.Adj r b ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

abbrev Off (G : SimpleGraph V) (r : V) := {z | ¬covers G r z}
theorem off {x : V} : x∈Off G r ↔ Gᶜ.Adj r x :=
  ⟨fun h => ⟨fun e => h (.inl e),fun e => h (.inr e)⟩,
    fun h a => a.elim h.ne (missing h)⟩

theorem brief (p : IsPkFree G 5) {i j : Off G r} (w : (G.induce (Off G r)).Walk i j)
    (ne : i.val≠j.val) : Brief G r i.val j.val := by
  induction w with
  | nil => exact (ne rfl).elim
  | @cons i u j iu w ih =>
    have a : G.Adj i.val u.val:=iu
    have ru:=off.mp u.property
    by_cases ij : G.Adj i.val j.val
    · exact .inl ij
    by_cases uj : G.Adj u.val j.val
    · exact .inr (.inl ⟨_,ru,a,uj⟩)
    rcases ih (fun e => ij (e ▸ a)) with e|⟨b,rb,ub,bj⟩|⟨b,c,rb,rc,ub,bc,cj⟩
    · exact (uj e).elim
    · exact .inr (.inr ⟨_,_,ru,rb,a,ub,bj⟩)
    by_cases ib : G.Adj i.val b
    · exact .inr (.inr ⟨_,_,rb,rc,ib,bc,cj⟩)
    by_cases ic : G.Adj i.val c
    · exact .inr (.inl ⟨_,rc,ic,cj⟩)
    by_cases uc : G.Adj u.val c
    · exact .inr (.inr ⟨_,_,ru,rc,a,uc,cj⟩)
    by_cases bj : G.Adj b j.val
    · exact .inr (.inr ⟨_,_,ru,rb,a,ub,bj⟩)
    exact (path p a ub bc cj ib ic ij uc uj bj).elim

theorem prepare (p : IsPkFree G 5) (pc : (G.induce (Off G r)).Preconnected)
    (rx : Gᶜ.Adj r x) (ry : Gᶜ.Adj r y) (rd : Gᶜ.Adj r d) (xd : x≠d) :
    ∃ S, Ready G r x y S ∧ x∈S ∧ y∈S := by
  have go {s t} (rs : Gᶜ.Adj r s) (rt : Gᶜ.Adj r t) (ne : s≠t) : Brief G r s t :=
    brief p (pc ⟨s,off.mpr rs⟩ ⟨t,off.mpr rt⟩).some ne
  by_cases eq : x=y
  · subst y
    have nbr : ∃ z, Gᶜ.Adj r z ∧ G.Adj x z := by
      rcases go rx rd xd with e|⟨a,h,e,_⟩|⟨a,b,h,_,e,_⟩
      · exact ⟨d,rd,e⟩
      · exact ⟨a,h,e⟩
      · exact ⟨a,h,e⟩
    obtain ⟨z,h,e⟩:=nbr
    have c:=Chain.start e rx h
    exact ⟨_,⟨x,z,.inl rfl,.inr e,c,rfl⟩,c.left,c.left⟩
  by_cases xy : G.Adj x y
  · have c:=Chain.start xy rx ry
    exact ⟨_,⟨x,y,.inl rfl,.inl rfl,c,rfl⟩,c.left,c.right⟩
  have two {a} (ra : Gᶜ.Adj r a) (xa : G.Adj x a) (ay : G.Adj a y) :
      ∃ S, Ready G r x y S ∧ x∈S ∧ y∈S := by
    have c:=Chain.start xa rx ra
    exact ⟨_,⟨x,a,.inl rfl,.inr ay.symm,c,rfl⟩,c.left,(c.next ay xy ry).right⟩
  rcases go rx ry eq with e|⟨a,h,e,f⟩|⟨a,b,ra,rb,xa,ab,by'⟩
  · exact (xy e).elim
  · exact two h e f
  by_cases xb : G.Adj x b
  · exact two rb xb by'
  by_cases ay : G.Adj a y
  · exact two ra xa ay
  have c:=Chain.start ab ra rb
  exact ⟨_,⟨a,b,.inr xa,.inr by'.symm,c,rfl⟩,
    (c.rev.next xa.symm (fun e => xb e.symm) rx).right,(c.next by' ay ry).right⟩
end Op606Five

namespace Op606Five
open SimpleGraph Op606Region
set_option maxHeartbeats 1900000
variable {V : Type*} {G : SimpleGraph V} {r u v x y z a b c d : V}

theorem propagate {T : Set V} (pc : (G.induce T).Preconnected) (P : V → Prop)
    (hx : x∈T) (px : P x) (step : ∀ ⦃z w⦄, z∈T → w∈T → G.Adj z w → P w → P z)
    {y} (hy : y∈T) : P y := by
  have go {i j : T} (walk : (G.induce T).Walk i j) (hj : P j.val) : P i.val := by
    induction walk with
    | nil => exact hj
    | cons e _ ih => exact step (Subtype.property _) (Subtype.property _) e (ih hj)
  exact go (pc ⟨y,hy⟩ ⟨x,hx⟩).some px

theorem enlarge [Fintype V] (pc : (G.induce (Off G r)).Preconnected)
    (rx : Gᶜ.Adj r x) (ry : Gᶜ.Adj r y) {B : Set V}
    (ready : Ready G r x y B) (xb : x∈B) (yb : y∈B ∨ G.Adj y x) :
    ∃ S, Ready G r x y S ∧ B⊆S ∧ ∀ z, Gᶜ.Adj r z → z∉S → ∀ s∈S, G.Adj z s := by
  classical
  let A : Set (Set V) := {S | Ready G r x y S ∧ B⊆S}
  obtain ⟨S,⟨rd,bs⟩,maxi⟩:=(Set.toFinite A).exists_maximal ⟨B,ready,Set.Subset.rfl⟩
  refine ⟨S,rd,bs,?_⟩
  obtain ⟨u,v,xu,yv,h,rfl⟩:=rd
  let S:=reach G r u v
  have xs : x∈S:=bs xb
  let good (t : V) := t∈S ∨ ∀ s∈S, G.Adj t s
  have all {z} (rz : Gᶜ.Adj r z) : good z := by
    refine propagate pc good (off.mpr rx) (.inl xs) ?_ (off.mpr rz)
    intro t w ht hw tw gw
    have rt:=off.mp ht
    have rw':=off.mp hw
    by_cases ts : t∈S
    · exact .inl ts
    right
    rcases gw with ws|full
    · exact fun _ hs => outside rt ts ws hs tw
    by_cases tx : G.Adj t x
    · exact fun _ hs => outside rt ts xs hs tx
    exfalso
    have none (s) (hs : s∈S) : ¬G.Adj t s:=fun e => tx (outside rt ts hs xs e)
    have wx:=full x xs
    have wx' : ∃ i j, Ready G r x y (reach G r i j) ∧ Chain G r i j x w := by
      by_cases yw : G.Adj y w
      · have ch:=Chain.start wx.symm rx rw'
        exact ⟨x,w,⟨x,w,.inl rfl,.inr yw,ch,rfl⟩,ch⟩
      have yx:=yb.resolve_left (fun h => yw (full y (bs h)).symm)
      have ch:=Chain.start yx.symm rx ry
      exact ⟨x,y,⟨x,y,.inl rfl,.inl rfl,ch,rfl⟩,ch.rev.next wx.symm yw rw'⟩
    obtain ⟨i,j,rdy,ch⟩:=wx'
    have wt:=ch.next tw.symm (fun e => tx e.symm) rt
    have sup : S⊆reach G r i j:=fun s hs =>
      (wt.rev.next (full s hs) (none s hs) hs.choose_spec.sites.2.1).right
    exact ts (maxi (show reach G r i j∈A from ⟨rdy,bs.trans sup⟩) sup wt.right)
  exact fun z rz nz => (all rz).resolve_left nz

theorem position [Fintype V] (p : IsPkFree G 5) (pc : (G.induce (Off G r)).Preconnected)
    (rx : Gᶜ.Adj r x) (ry : Gᶜ.Adj r y) (ra : Gᶜ.Adj r a) (rd : Gᶜ.Adj r d)
    (ab : G.Adj a b) (db : Gᶜ.Adj d b)
    (nb : Gᶜ.Adj x b ∨ (G.Adj x b ∧ G.Adj y b ∧ ¬G.Adj x a)) :
    ∃ S, Ready G r x y S ∧ a∈S ∧ ∃ z∈S, ¬G.Adj b z := by
  have diff : ∃ t, Gᶜ.Adj r t ∧ x≠t:=by
    by_cases e : x=a
    · exact ⟨d,rd,fun f => missing db (f ▸ (e.symm ▸ ab))⟩
    exact ⟨a,ra,e⟩
  obtain ⟨t,rt,xt⟩:=diff
  obtain ⟨B,ready,xb,yb⟩:=prepare p pc rx ry rt xt
  obtain ⟨S,rs,bs,sup⟩:=enlarge pc rx ry ready xb (.inl yb)
  have xs:=bs xb
  have ys:=bs yb
  rcases nb with miss|⟨_,_,xa⟩
  · by_cases sa : a∈S
    · exact ⟨S,rs,sa,x,xs,missing miss.symm⟩
    have c:=Chain.start (sup a ra sa x xs).symm rx ra
    exact ⟨_,⟨x,a,.inl rfl,.inr (sup a ra sa y ys).symm,c,rfl⟩,c.right,x,c.left,missing miss.symm⟩
  have sa : a∈S:=by by_contra h;exact xa (sup a ra h x xs).symm
  by_cases sd : d∈S
  · exact ⟨S,rs,sa,d,sd,missing db.symm⟩
  have dx:=sup d rd sd x xs
  have dy:=sup d rd sd y ys
  have c:=Chain.start dx.symm rx rd
  have hint : y∈reach G r x d ∨ G.Adj y x:=by
    by_cases yx : G.Adj y x
    · exact .inr yx
    exact .inl (c.next dy (fun e => yx e.symm) ry).right
  obtain ⟨T,rdy,sub,wide⟩:=enlarge pc rx ry ⟨x,d,.inl rfl,.inr dy.symm,c,rfl⟩ c.left hint
  exact ⟨T,rdy,by by_contra h;exact xa (wide a ra h x (sub c.left)).symm,
    d,sub c.right,missing db.symm⟩
end Op606Five

namespace Op606Five
open SimpleGraph Op606Region
set_option maxHeartbeats 1800000
variable {V : Type*} {G : SimpleGraph V} {r u v x y z a b c d s t : V}

def Lock (G : SimpleGraph V) (a b s : V) : Prop :=
  ∀ q, ¬G.Adj a q → ¬G.Adj b q → ¬G.Adj s q

def Dark (G : SimpleGraph V) (S : Set V) (s : V) : Prop := ∀ w∈S, ¬G.Adj s w

theorem shadow (p : IsPkFree G 5) (st : G.Adj s t)
    (dark : Dark G (reach G r u v) s) (ch : Chain G r u v x y)
    (tx : ¬G.Adj t x) (ty : ¬G.Adj t y) : Dark G (reach G r u v) t := by
  have fan {i j k} (h : Chain G r u v i j) (jk : G.Adj j k) (ik : ¬G.Adj i k)
      (rk : Gᶜ.Adj r k) (ti : ¬G.Adj t i) (tj : ¬G.Adj t j) : ¬G.Adj t k := by
    intro tk
    exact path p st tk jk.symm h.sites.1.symm (dark k (h.next jk ik rk).right)
      (dark j h.right) (dark i h.left) tj ti (fun e => ik e.symm)
  have eq {i j} (h : Chain G r u v i j) :
      (¬G.Adj t i ∧ ¬G.Adj t j) ↔ (¬G.Adj t u ∧ ¬G.Adj t v) := by
    induction h with
    | start => exact Iff.rfl
    | rev _ ih => exact and_comm.trans ih
    | @next i j k h jk ik rk ih =>
      refine Iff.trans ?_ ih
      constructor
      · rintro ⟨tj,tk⟩
        exact ⟨fan (h.next jk ik rk).rev h.sites.1.symm (fun e => ik e.symm) h.sites.2.1 tk tj,tj⟩
      · rintro ⟨ti,tj⟩
        exact ⟨tj,fan h jk ik rk ti tj⟩
  rintro w ⟨q,h⟩
  exact ((eq h).mpr ((eq ch).mp ⟨tx,ty⟩)).1

theorem locked (p : IsPkFree G 5) (ha : a∈reach G r u v) (hd : d∈reach G r u v)
    (ba : G.Adj b a) (bd : ¬G.Adj b d)
    (st : G.Adj s t) (old : Lock G a b s)
    (ds : Dark G (reach G r u v) s) (dt : Dark G (reach G r u v) t) :
    Lock G a b t := by
  intro q aq bq tq
  have sq:=old q aq bq
  have bt : G.Adj b t:=by
    by_contra no
    exact old t (fun e => dt _ ha e.symm) no st
  have agree {i j} (h : Chain G r u v i j) (qi : G.Adj q i) : G.Adj q j := by
    by_contra qj
    exact path p st tq qi h.sites.1 sq (ds i h.left) (ds j h.right) (dt i h.left) (dt j h.right) qj
  have dq : Dark G (reach G r u v) q:=by
    intro i hi qi
    apply aq
    exact (spread (P:=G.Adj q) (fun _ _ h => ⟨agree h,agree h.rev⟩) hi ha qi).symm
  have nextB {i j} (h : Chain G r u v i j) (bi : G.Adj b i) : G.Adj b j := by
    by_contra bj
    exact path p tq.symm bt.symm bi h.sites.1 (fun e => bq e.symm) (dq i h.left)
      (dq j h.right) (dt i h.left) (dt j h.right) bj
  exact bd (spread (P:=G.Adj b) (fun _ _ h => ⟨nextB h,nextB h.rev⟩) ha hd ba)

abbrev Lose (G : SimpleGraph V) (x y s : V) := ¬CopsCanWinFrom G 2 ![x,y] s

theorem flip (l : Lose G x y s) : Lose G y x s := by
  intro win
  have h:=Op606Triangle.reindex (Equiv.swap (0:Fin 2) 1) win
  have eq : (fun i => ![y,x] (Equiv.swap (0:Fin 2) 1 i)) = ![x,y]:=by
    funext i;fin_cases i <;> simp
  rw [eq] at h
  exact l h

theorem hidden (l : Lose G x y s) : Gᶜ.Adj s x:=
  ⟨fun e => l (Op606Rotation.covered_win ⟨0,.inl e.symm⟩),
    fun e => l (Op606Rotation.covered_win ⟨0,.inr e.symm⟩)⟩

theorem escape (l : Lose G x y s) (xu : covers G x u) (yv : covers G y v) :
    ∃ t, (t=s ∨ G.Adj s t) ∧ Lose G u v t := by
  by_contra! none
  apply l
  refine .step _ _ ![u,v] ?_ ?_
  · intro i;fin_cases i
    · exact xu.imp Eq.symm id
    · exact yv.imp Eq.symm id
  exact none

theorem attack (l : Lose G x y s) (xa : covers G x a) (yb : covers G y b)
    (lock : Lock G a b s) (bs : G.Adj b s) : False := by
  obtain ⟨t,e,lt⟩:=escape l xa yb
  have at' := missing (hidden lt).symm
  have bt := missing (hidden (flip lt)).symm
  rcases e with eq|st
  · subst t;exact bt bs
  exact lock t at' bt st

end Op606Five

namespace Op606Five
open SimpleGraph Op606Region
set_option maxHeartbeats 1600000
variable {V : Type*} {G : SimpleGraph V} {r u v x y z a b c d s t : V}

theorem patrol (p : IsPkFree G 5) (ha : a∈reach G r u v) (hd : d∈reach G r u v)
    (ba : G.Adj b a) (bd : ¬G.Adj b d) (br : G.Adj b r)
    (l : Lose G x y r) (xu : covers G x u) (yv : covers G y v)
    (init : Lock G a b r) : False := by
  let P (i j : V) := ∃ s, Lose G i j s ∧ Lock G a b s ∧ Dark G (reach G r u v) s ∧ G.Adj b s
  have step {i j m n s} (ch : Chain G r u v i j) (l : Lose G m n s)
      (mi : covers G m i) (nj : covers G n j) (old : Lock G a b s)
      (ds : Dark G (reach G r u v) s) (bs : G.Adj b s) : P i j := by
    obtain ⟨t,e,lt⟩:=escape l mi nj
    rcases e with eq|st
    · subst t;exact ⟨s,lt,old,ds,bs⟩
    have dt:=shadow p st ds ch (missing (hidden lt)) (missing (hidden (flip lt)))
    exact ⟨t,lt,locked p ha hd ba bd st old ds dt,dt,by
      by_contra no;exact old t (fun e => dt _ ha e.symm) no st⟩
  have go {i j} (ch : Chain G r u v i j) : P i j := by
    induction ch with
    | start e g f =>
      exact step (.start e g f) l xu yv init (fun _ h => missing h.choose_spec.sites.2.1) br
    | rev h ih =>
      obtain ⟨s,ls,h1,h2,h3⟩:=ih
      exact ⟨s,flip ls,h1,h2,h3⟩
    | next h yz xz rz ih =>
      obtain ⟨s,ls,h1,h2,h3⟩:=ih
      exact step (h.next yz xz rz) ls (.inr h.sites.1) (.inr yz) h1 h2 h3
  obtain ⟨j,h⟩:=ha
  obtain ⟨s,ls,lk,_,bs⟩:=go h
  exact attack (flip ls) (.inr h.sites.1.symm) (.inr ba.symm) lk bs

theorem force [Fintype V] (p : IsPkFree G 5) (pc : (G.induce (Off G r)).Preconnected)
    (ba : G.Adj b a) (br : G.Adj b r) (ra : Gᶜ.Adj r a)
    (rd : Gᶜ.Adj r d) (db : Gᶜ.Adj d b) (init : Lock G a b r)
    (l : Lose G x y r) (miss : Gᶜ.Adj x b ∨ (G.Adj x b ∧ G.Adj y b ∧ ¬G.Adj x a)) : False := by
  obtain ⟨_,⟨u,v,xu,yv,_,rfl⟩,ha,w,hw,bw⟩:=
    position p pc (hidden l) (hidden (flip l)) ra rd ba.symm db miss
  exact patrol p ha hw ba bw br l xu yv init

theorem win [Fintype V] (p : IsPkFree G 5) (pc : (G.induce (Off G r)).Preconnected)
    (ba : G.Adj b a) (br : G.Adj b r) (ra : Gᶜ.Adj r a)
    (rd : Gᶜ.Adj r d) (db : Gᶜ.Adj d b) (init : Lock G a b r)
    (C : Fin 2 → V) : CopsCanWinFrom G 2 C r := by
  have eq : C=![C 0,C 1]:=by funext i;fin_cases i <;>rfl
  rw [eq]
  by_contra l
  by_cases xb : G.Adj (C 0) b
  swap
  · exact force p pc ba br ra rd db init l (.inl ⟨fun e => missing (hidden l) (e.symm ▸ br.symm),xb⟩)
  by_cases yb : G.Adj (C 1) b
  swap
  · exact force p pc ba br ra rd db init (flip l)
      (.inl ⟨fun e => missing (hidden (flip l)) (e.symm ▸ br.symm),yb⟩)
  exact force p pc ba br ra rd db init l (.inr ⟨xb,yb,fun xa => attack l (.inr xa) (.inr yb) init br⟩)
end Op606Five

namespace Op606Five
open SimpleGraph Op606Region
set_option maxHeartbeats 2000000
variable {V : Type*} {G : SimpleGraph V} {r a b : V}

theorem remove (hc : G.Connected) (ba : G.Adj b a) (br : G.Adj b r)
    (ra : Gᶜ.Adj r a) (h : Lock G a b r) : (G.induce {x | x≠r}).Connected := by
  let T:= {x | x≠r}
  let H:=G.induce T
  let t : T:=⟨b,br.ne⟩
  let u : T:=⟨a,ra.ne.symm⟩
  have step {x} (hx : x∈T) (rx : G.Adj r x) : H.Reachable t ⟨x,hx⟩:=by
    by_cases bx : G.Adj b x
    · exact (show H.Adj t ⟨x,hx⟩ from bx).reachable
    have ax : G.Adj a x:=by by_contra no;exact h x no bx rx
    exact (show H.Adj t u from ba).reachable.trans (show H.Adj u ⟨x,hx⟩ from ax).reachable
  have go {x y} (w : G.Walk x y) (eq : y=b) (hx : x∈T) : H.Reachable t ⟨x,hx⟩ := by
    induction w with
    | nil => subst_vars;exact .rfl
    | @cons x z y e w ih =>
      by_cases zr : z=r
      · exact step hx (zr ▸ e.symm)
      exact (ih eq zr).trans (show H.Adj ⟨z,zr⟩ ⟨x,hx⟩ from e.symm).reachable
  have reach (x : T) : H.Reachable t x := go (hc x.val b).some rfl x.property
  letI : Nonempty {x | x≠r}:=⟨t⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem liftOne (w : ∀ C, CopsCanWinFrom G 2 C r)
    (red : HasCopWinStrategy (G.induce {x | x≠r}) 2) : HasCopWinStrategy G 2 := by
  let T:={x | x≠r}
  let H:=G.induce T
  let lift (C : Fin 2 → T) (i : Fin 2) := (C i).val
  have move {C D : Fin 2 → T} (h : ∀ i, D i=C i ∨ H.Adj (C i) (D i)) :
      ∀ i, lift D i=lift C i ∨ G.Adj (lift C i) (lift D i) :=
    fun i => (h i).imp (congrArg Subtype.val) id
  have play {C x} (p : CopsCanWinFrom H 2 C x) : CopsCanWinFrom G 2 (lift C) x.val := by
    induction p with
    | capture C x h =>
      obtain ⟨i,e⟩:=h
      exact .capture _ _ ⟨i,congrArg Subtype.val e⟩
    | step_capture C x D m h =>
      obtain ⟨i,e⟩:=h
      exact .step_capture _ _ _ (move m) ⟨i,congrArg Subtype.val e⟩
    | step C x D m _ ih =>
      refine .step _ _ _ (move m) ?_
      intro y my
      by_cases eq : y=r
      · subst y;exact w _
      exact ih ⟨y,eq⟩ (my.imp (fun e => Subtype.ext e) id)
  obtain ⟨C,ok⟩:=red
  refine ⟨lift C,fun x => ?_⟩
  by_cases e : x=r
  · subst x;exact w _
  exact play (ok ⟨x,e⟩)

theorem freePair (loss : ¬HasCopWinStrategy G 2) (x y : V) :
    ∃ d, Gᶜ.Adj x d ∧ Gᶜ.Adj y d := by
  have l : ∃ d, Lose G x y d:=by
    by_contra! no
    exact loss ⟨![x,y],no⟩
  obtain ⟨d,h⟩:=l
  exact ⟨d,(hidden h).symm,(hidden (flip h)).symm⟩

universe w
theorem bound {V : Type w} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (p : IsPkFree G 5) : HasCopWinStrategy G 2 := by
  classical
  let claim (m : ℕ) := ∀ (W : Type w) [Fintype W] (H : SimpleGraph W), Fintype.card W=m →
    H.Connected → IsPkFree H 5 → HasCopWinStrategy H 2
  have all (m) : claim m:=by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ H card con hp
      by_contra loss
      have min (T : Set W) (proper : T≠Set.univ) (conn : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) 2 := by
        obtain ⟨x,hx⟩ : ∃ x, x∉T:=by by_contra! full;exact proper (Set.eq_univ_of_forall full)
        exact ih (Fintype.card T) (card ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl conn
          (restrictP hp T)
      obtain ⟨x⟩:=con.nonempty
      obtain ⟨y,xy,_⟩:=freePair loss x x
      obtain ⟨z,xz,yz⟩:=freePair loss x y
      obtain ⟨a,b,r,ab,br,ar,h⟩:=p5_free_domineering_path H con hp ⟨x,y,z,xy,xz,yz⟩
      have lk : Lock H a b r:=fun q aq bq rq => (h q rq).elim aq bq
      have pc : (H.induce (Off H r)).Preconnected:=
        pk_free_minimal_cop_counterexample_antineighborhood_preconnected H con
          (by decide : 5≤5) hp loss min r
      obtain ⟨d,rd,bd⟩:=freePair loss r b
      have w:=win hp pc ab.symm br ar.symm rd bd.symm lk
      have conn:=remove con ab.symm br ar.symm lk
      have proper : {t | t≠r}≠(Set.univ:Set W):=by
        intro e
        have : r∈{t | t≠r}:=e ▸ Set.mem_univ r
        exact this rfl
      exact loss (liftOne w (min _ proper conn))
  exact all _ V G rfl hc p
end Op606Five

theorem p5_free_two_cop_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsPkFree G 5) : HasCopWinStrategy G 2 := by
  exact Op606Five.bound G hc hp

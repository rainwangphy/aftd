import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourResilient
import AFTD.Kb.GameTheoryEconomics.Ef1FourStarEndgame
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_four_inactive

Topic: fair_division   Node: 5f1dc1f95abf

Provenance: helper lemma. For the six-item case of OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Auxiliary lemma of the singleton eligibility argument.

For four agents and six items, choose three marks. For each agent declare eligible every item strictly above empty. An agent with no such item may instead have one eligible favorite. Suppose some agent has no singleton above empty, the three other items are at most empty for everyone, and the three marks have a matching to eligible agents after any one agent is omitted. Then complete EF1 with one deletion total per comparison holds.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace EfInactive
open Finset Ef1SmallPairs EfEnd

variable {v : Values} {H X Y Z W : Bag} {A B C x y z : G} {i j k l : I}

structure Frame (v : Values) (H : Bag) : Prop where
  lo : ∀ i x, x ∉ H → v i {x} ≤ v i ∅
  no : ¬ Solution v

lemma Frame.play (h : Frame v H) (t : Four i j k l) (p : Pack X Y Z W)
    (hi : Good (v i) X Y Z W) (hj : Good (v j) Y X Z W)
    (hk : Good (v k) Z X Y W) (hl : Good (v l) W X Y Z) : False := by
  let F (a : I) := if a = i then X else if a = j then Y else if a = k then Z else W
  have fi : F i = X := by simp [F]
  have fj : F j = Y := by simp [F,t.ij.symm]
  have fk : F k = Z := by simp [F,t.ik.symm,t.jk.symm]
  have fl : F l = W := by simp [F,t.il.symm,t.jl.symm,t.kl.symm]
  apply h.no
  apply realize F
  · intro g
    rcases p g with a|a|a|a
    · refine ⟨i,by simp only [fi]; exact a.1,fun b hb => ?_⟩
      change g ∈ F b at hb
      rcases t.all b with rfl|rfl|rfl|rfl
      · rfl
      · rw [fj] at hb; exact (a.2.1 hb).elim
      · rw [fk] at hb; exact (a.2.2.1 hb).elim
      · rw [fl] at hb; exact (a.2.2.2 hb).elim
    · refine ⟨j,by simp only [fj]; exact a.1,fun b hb => ?_⟩
      change g ∈ F b at hb
      rcases t.all b with rfl|rfl|rfl|rfl
      · rw [fi] at hb; exact (a.2.1 hb).elim
      · rfl
      · rw [fk] at hb; exact (a.2.2.1 hb).elim
      · rw [fl] at hb; exact (a.2.2.2 hb).elim
    · refine ⟨k,by simp only [fk]; exact a.1,fun b hb => ?_⟩
      change g ∈ F b at hb
      rcases t.all b with rfl|rfl|rfl|rfl
      · rw [fi] at hb; exact (a.2.1 hb).elim
      · rw [fj] at hb; exact (a.2.2.1 hb).elim
      · rfl
      · rw [fl] at hb; exact (a.2.2.2 hb).elim
    · refine ⟨l,by simp only [fl]; exact a.1,fun b hb => ?_⟩
      change g ∈ F b at hb
      rcases t.all b with rfl|rfl|rfl|rfl
      · rw [fi] at hb; exact (a.2.1 hb).elim
      · rw [fj] at hb; exact (a.2.2.1 hb).elim
      · rw [fk] at hb; exact (a.2.2.2 hb).elim
      · rfl
  intro a b
  rcases t.all a with rfl|rfl|rfl|rfl <;> rcases t.all b with rfl|rfl|rfl|rfl <;>
    simp only [fi,fj,fk,fl] <;>
    first | exact Or.inl le_rfl | exact hi.1 | exact hi.2.1 | exact hi.2.2 |
      exact hj.1 | exact hj.2.1 | exact hj.2.2 | exact hk.1 | exact hk.2.1 | exact hk.2.2 |
      exact hl.1 | exact hl.2.1 | exact hl.2.2

lemma Frame.play3 (h : Frame v H) (t : Trio i j k) (p : Pack X Y Z ∅)
    (hi : Good (v i) X Y Z ∅) (hj : Good (v j) Y X Z ∅)
    (hk : Good (v k) Z X Y ∅) (hl : ∀ l, Good (v l) ∅ X Y Z) : False := by
  obtain ⟨l,tl⟩ := t.more
  exact h.play tl p hi hj hk (hl l)

lemma Frame.soft (h : Frame v H) (a : A ∈ H) (d : x ∉ H) (p : v i ∅ ≤ v i X) :
    Pass (v i) X {A,x} :=
  drop2 (apart a d) ((h.lo i x d).trans p)

lemma Frame.pos (h : Frame v H) (b : B ∈ H) (c : C ∈ H) (f : y ∉ H) (g : z ∉ H)
    (p : v i ∅ ≤ v i X) : Good (v i) X {B,y} {C,z} ∅ :=
  ⟨h.soft b f p,h.soft c g p,.inl p⟩

lemma Frame.three (h : Frame v H) (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Good (v i) {A,x} {B,y} {C,z} ∅) (hj : Good (v j) {B,y} {A,x} {C,z} ∅)
    (hk : Good (v k) {C,z} {A,x} {B,y} ∅) : False :=
  h.play3 t r.pairs hi hj hk (fun _ =>
    ⟨h.soft r.a r.x0 le_rfl,h.soft r.b r.y0 le_rfl,h.soft r.c r.z0 le_rfl⟩)

structure Seat (v : Values) (H : Bag) (A B C : G) : Prop extends Frame v H where
  pop : ∀ g, g ∉ H → Many (Likes v {A,g})
  bq : ∀ g, g ∉ H → ∀ i, v i {B,g} ≤ v i ∅
  cq : ∀ g, g ∉ H → ∀ i, v i {C,g} ≤ v i ∅

lemma Seat.rev (h : Seat v H A B C) : Seat v H A C B := ⟨h.toFrame,h.pop,h.cq,h.bq⟩

def Wide (v : Values) (B C : G) :=
  ∀ i j, ∃ k, k ≠ i ∧ k ≠ j ∧ (Likes v {B} k ∨ Likes v {C} k)

lemma Wide.rev (w : Wide v B C) : Wide v C B := by
  intro i j
  obtain ⟨k,e,f,a⟩ := w i j
  exact ⟨k,e,f,a.elim Or.inr Or.inl⟩

lemma Seat.demand (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Trio i j k) (p : Likes v {A,x} i)
    (q : Eligible v A x B y j) (s : Eligible v A x C z k) : False := by
  apply h.three r t (h.pos r.b r.c r.y0 r.z0 p.le)
  · refine ⟨?_,take2 (apart r.b r.y0) ((h.cq _ r.z0 j).trans q.1.le),
      take2 (apart r.b r.y0) q.1.le⟩
    exact q.2.elim (take2 (apart r.b r.y0)) (drop2 (apart r.a r.x0))
  · refine ⟨?_,take2 (apart r.c r.z0) ((h.bq _ r.y0 k).trans s.1.le),
      take2 (apart r.c r.z0) s.1.le⟩
    exact s.2.elim (take2 (apart r.c r.z0)) (drop2 (apart r.a r.x0))

lemma Seat.common (h : Seat v H A B C) (w : Wide v B C) (r : Row H A B C x y z)
    (e : j ≠ k) (q : Eligible v A x B y j) (s : Eligible v A x C z k) : False := by
  obtain ⟨i,f,g,hb⟩ := w j k
  by_cases p : v i ∅ < v i {A,x}
  · exact h.demand r ⟨f,g,e⟩ p q s
  rcases hb with b|c
  · obtain ⟨l,d,hl⟩ := h.pop _ r.x0 k
    by_cases u : l = i
    · subst l; exact p hl
    exact h.demand r ⟨u,d,g⟩ hl ⟨b,.inl ((le_of_not_gt p).trans b.le)⟩ s
  obtain ⟨l,d,hl⟩ := h.pop _ r.x0 j
  by_cases u : l = i
  · subst l; exact p hl
  exact h.demand r ⟨d,u,f.symm⟩ hl q ⟨c,.inl ((le_of_not_gt p).trans c.le)⟩

lemma Seat.right (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Trio i j k) (w : Large v A B y i) (q : Weak v A B y x j)
    (p : Last v A B C y z k) : False := by
  have y0 (d) := h.bq _ r.y0 d
  have z0 (d) := h.cq _ r.z0 d
  have e := apart r.b r.y0
  have u := apart r.c r.z0
  apply h.play3 t r.right
  · rcases w with w|w
    · exact ⟨.inl ((h.lo _ _ r.x0).trans w.le),.inl ((z0 _).trans w.le),.inl w.le⟩
    exact ⟨mid3 r.ab e ((h.lo _ _ r.x0).trans w.le),mid3 r.ab e ((z0 _).trans w.le),
      mid3 r.ab e w.le⟩
  · exact ⟨q.take r.a r.b r.y0 r.ab,single x (z0 _),single x le_rfl⟩
  · exact ⟨p.2.elim (take2 u) (drop3 r.ab (apart r.a r.y0)),
      take2 u ((h.lo _ _ r.x0).trans p.1.le),take2 u p.1.le⟩
  exact fun d => ⟨drop3 r.ab (apart r.a r.y0) (y0 d),drop1 x le_rfl,.inl (z0 d)⟩

def Ready (v : Values) (C : G) (i : I) := Likes v {C} i ∨ ∀ w, v i {w} ≤ v i {C}

lemma Seat.low (h : Seat v H A B C) (p : Ready v C i) (e : x ∉ H) :
    v i {x} ≤ v i {C} :=
  p.elim (fun w => (h.lo i x e).trans w.le) (fun f => f x)

lemma Ready.pass (p : Ready v C i) (x : G) : Pass (v i) {C} {x} :=
  p.elim (fun w => drop1 x w.le) (fun f => .inl (f x))

lemma Seat.double (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (p : Likes v {A,x} i) (cj : Ready v C j)
    (nl : v l {C} ≤ v l ∅) (pk : v k {C} ≤ v k {B}) (qx : v k {x} ≤ v k {B,y})
    (qz : v k {z} ≤ v k {B} ∨ v k {z} ≤ v k {B,y}) (ql : Pass (v l) {z} {A,x}) :
    False := by
  have e := apart r.a r.x0
  have f := apart r.b r.y0
  apply h.play t r.two
  · exact ⟨drop1 _ p.le,h.soft r.b r.y0 p.le,drop1 _ p.le⟩
  · exact ⟨drop2 e (h.low cj r.x0),drop2 f (h.low cj r.y0),cj.pass _⟩
  · exact ⟨drop2 e qx,take2 f pk,qz.elim (take2 f) (fun d => .inl d)⟩
  exact ⟨ql,single _ nl,single _ (h.bq _ r.y0 _)⟩

lemma Seat.weakLast (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (p : Likes v {A,x} i) (w : Likes v {B} k)
    (hi : v k {A,x} ≤ v k {B}) (hc : v k {C} ≤ v k {B})
    (sl : v l {C} ≤ v l ∅)
    (pj : v j {A,x} ≤ v j ∅) (pl : v l {A,x} ≤ v l ∅) : False := by
  have f := apart r.b r.y0
  apply h.play t r.two
  · exact ⟨drop1 _ p.le,h.soft r.b r.y0 p.le,drop1 _ p.le⟩
  · exact ⟨single _ pj,single _ (h.bq _ r.y0 _),single _ (h.lo _ _ r.z0)⟩
  · exact ⟨take2 f hi,take2 f hc,take2 f ((h.lo _ _ r.z0).trans w.le)⟩
  exact ⟨single _ pl,single _ sl,single _ (h.bq _ r.y0 _)⟩

lemma Seat.twin (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (nl : v l {C} ≤ v l ∅)
    (ci' : v i {A,x} ≤ v i {C}) (pj : Likes v {A,x} j)
    (pk : v k {A,x} ≤ v k ∅) (pl : v l {A,x} ≤ v l ∅) : False := by
  by_cases bk : Likes v {B} k
  · exact h.demand r t.toTrio.rot pj ⟨bk,.inl (pk.trans bk.le)⟩ ⟨ci,.inl ci'⟩
  by_cases bl : Likes v {B} l
  · exact h.demand r t.back.toTrio.rot pj ⟨bl,.inl (pl.trans bl.le)⟩ ⟨ci,.inl ci'⟩
  have s : Four j k i l := ⟨t.toTrio.rot,t.jl,t.kl,t.il⟩
  rcases le_total (v i {C}) (v i {B}) with u|u
  · exact h.weakLast r s pj (ci.trans_le u) (ci'.trans u) u nl pk pl
  exact h.rev.weakLast r.swapB.swapY s pj ci ci' u (le_of_not_gt bl) pk pl

lemma Seat.singles (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l)
    (gi : Good (v i) {A,B,y} {C} {x} {z}) (cj : Ready v C j)
    (qj : Pass (v j) {C} {A,B,y})
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (pk : Weak v A B y x k) (pl : Weak v A B y z l) : False :=
  h.play t r.one gi ⟨qj,cj.pass _,cj.pass _⟩
    ⟨pk.take r.a r.b r.y0 r.ab,single _ nk,single _ (h.lo _ _ r.z0)⟩
    ⟨pl.take r.a r.b r.y0 r.ab,single _ nl,single _ (h.lo _ _ r.x0)⟩

lemma Seat.bound (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Ready v C i) (cj : Ready v C j)
    (qj : Pass (v j) {C} {A,B,y})
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (pk : Weak v A B y x k) (pl : Weak v A B y z l) :
    v i {A,B,y} ≤ v i ∅ ∧ v i {A,y} ≤ v i {C} := by
  have f (w : Likes v {A,B,y} i ∨ v i {C} < v i {A,y}) : False := by
    refine h.singles r t ?_ cj qj nk nl pk pl
    rcases w with p|p
    · exact ⟨drop1 _ p.le,drop1 _ p.le,drop1 _ p.le⟩
    have e := apart r.b r.y0
    exact ⟨mid3 r.ab e p.le,mid3 r.ab e ((h.low ci r.x0).trans p.le),
      mid3 r.ab e ((h.low ci r.z0).trans p.le)⟩
  exact ⟨le_of_not_gt (fun d => f (.inl d)),le_of_not_gt (fun d => f (.inr d))⟩

lemma Seat.noSplit (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Ready v C j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (pk : Weak v A B y x k) (pl : Weak v A B y z l) : False := by
  have qi : Pass (v i) {C} {A,B,y} := drop3 r.ab (apart r.a r.y0) ((h.bq _ r.y0 _).trans ci.le)
  obtain ⟨f,_⟩ := h.bound r t.flip cj (.inl ci) qi nk nl pk pl
  obtain ⟨u,w⟩ := h.bound r t (.inl ci) cj (single _ f) nk nl pk pl
  by_cases k0 : Likes v {A,y} k
  · exact h.right r.swapZ ⟨t.kl,t.ik.symm,t.il.symm⟩ (.inr k0) pl ⟨ci,.inl (u.trans ci.le)⟩
  by_cases l0 : Likes v {A,y} l
  · exact h.right r ⟨t.kl.symm,t.il.symm,t.ik.symm⟩ (.inr l0) pk ⟨ci,.inl (u.trans ci.le)⟩
  obtain ⟨m,e,hm⟩ := h.pop _ r.y0 i
  rcases t.all m with d|d|d|d <;> subst m
  · exact e rfl
  · exact h.twin r.swapX t ci nl w hm (le_of_not_gt k0) (le_of_not_gt l0)
  · exact k0 hm
  exact l0 hm

lemma Seat.pivot (h : Seat v H A B C) (r : Row H A B C x y z)
    (e : i ≠ j) (p : v i {B,y} ≤ v i {x}) (cj : Likes v {C} j)
    (q : v j {B,y} ≤ v j {C,z}) : False := by
  have pi : Weak v A B y x i := .inr p
  have qj : Last v A B C y z j := ⟨cj,.inr q⟩
  have small (d) (u : i ≠ d) (w : j ≠ d) : ¬ Large v A B y d :=
    fun g => h.right r ⟨u.symm,w.symm,e⟩ g pi qj
  obtain ⟨d,u,hd⟩ := h.pop _ r.y0 i
  have dj : j = d := by
    by_contra w
    exact small d u.symm w (.inr hd)
  subst d
  have miss (d) (u : i ≠ d) (w : j ≠ d) : v d {C} ≤ v d ∅ := by
    by_contra! z1
    have t : v d {A,B,y} ≤ v d ∅ := le_of_not_gt fun g => small d u w (.inl g)
    exact h.right r ⟨e.symm,w,u⟩ (.inr hd) pi ⟨z1,.inl (t.trans z1.le)⟩
  obtain ⟨k,l,t⟩ := moreFour e
  have pk : Weak v A B y x k := .inl (le_of_not_gt fun g => small k t.ik t.jk (.inl g))
  have pl : Weak v A B y z l := .inl (le_of_not_gt fun g => small l t.il t.jl (.inl g))
  by_cases ci : Likes v {C} i
  · exact h.noSplit r t ci (.inl cj) (miss _ t.ik t.jk) (miss _ t.il t.jl) pk pl
  obtain ⟨m,hm,pm⟩ := h.pop _ r.y0 j
  have mi : i = m := by
    by_contra g
    exact small m g hm.symm (.inr pm)
  subst m
  have e0 := apart r.b r.y0
  exact h.singles r t
    ⟨mid3 r.ab e0 ((le_of_not_gt ci).trans pm.le),
     mid3 r.ab e0 ((h.lo _ _ r.x0).trans pm.le),mid3 r.ab e0 ((h.lo _ _ r.z0).trans pm.le)⟩
    (.inl cj) (drop3 r.ab (apart r.a r.y0) ((h.bq _ r.y0 _).trans cj.le))
    (miss _ t.ik t.jk) (miss _ t.il t.jl) pk pl

lemma Seat.uncommon (h : Seat v H A B C) (r : Row H A B C x y z)
    (w : Wide v B C)
    (e : i ≠ j) (bi : Likes v {B} i) (ci : Likes v {C} i)
    (bj : Likes v {B} j) (cj : Likes v {C} j) : False := by
  rcases serial (v i {x}) (v i {B,y}) (v i {C,z}) (v j {x}) (v j {B,y}) (v j {C,z})
    with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact h.common w r e ⟨bi,.inr p⟩ ⟨cj,.inr q⟩
  · exact h.common w r e.symm ⟨bj,.inr q⟩ ⟨ci,.inr p⟩
  · exact h.pivot r e p cj q
  · exact h.pivot r e.symm q ci p
  · exact h.rev.pivot r.swapB.swapY e p bj q
  exact h.rev.pivot r.swapB.swapY e.symm q bi p

lemma otherHolder (t : Four i j k l) (p : Many (Likes v X))
    (ni : v i X ≤ v i ∅) (nj : v j X ≤ v j ∅) : Likes v X k := by
  obtain ⟨m,e,d⟩ := p l
  rcases t.all m with q|q|q|q <;> subst m
  · exact (not_lt_of_ge ni d).elim
  · exact (not_lt_of_ge nj d).elim
  · exact d
  exact (e rfl).elim

lemma Seat.relay (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i)
    (bi : v i {B} ≤ v i ∅) (bj : v j {B} ≤ v j ∅)
    (bk : Likes v {B} k) (ni : v i {A,x} ≤ v i ∅) (nj : v j {A,x} ≤ v j ∅)
    (hl : Likes v {A,x} l) : False := by
  have f := apart r.c r.z0
  have s : Four l k i j := ⟨⟨t.kl.symm,t.il.symm,t.ik.symm⟩,t.jl.symm,t.jk.symm,t.ij⟩
  apply h.play s r.swapB.swapY.two
  · exact ⟨drop1 _ hl.le,h.soft r.c r.z0 hl.le,drop1 _ hl.le⟩
  · exact ⟨h.soft r.a r.x0 bk.le,h.soft r.c r.z0 bk.le,drop1 _ bk.le⟩
  · exact ⟨take2 f (ni.trans ci.le),take2 f (bi.trans ci.le),
      take2 f ((h.lo _ _ r.y0).trans ci.le)⟩
  exact ⟨single _ nj,single _ bj,single _ (h.cq _ r.z0 _)⟩

lemma Seat.hit (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (bs : ∃ d, Likes v {B} d) :
    Likes v {A,x} i ∨ Likes v {A,x} j := by
  by_contra n
  have ni : v i {A,x} ≤ v i ∅ := le_of_not_gt (fun f => n (.inl f))
  have nj : v j {A,x} ≤ v j ∅ := le_of_not_gt (fun f => n (.inr f))
  have pk := otherHolder t (h.pop _ r.x0) ni nj
  have pl := otherHolder t.back (h.pop _ r.x0) ni nj
  by_cases bi : Likes v {B} i
  · exact h.demand r t.toTrio.rot.rot pk ⟨bi,.inl (ni.trans bi.le)⟩ ⟨cj,.inl (nj.trans cj.le)⟩
  by_cases bj : Likes v {B} j
  · exact h.demand r t.toTrio.rev pk ⟨bj,.inl (nj.trans bj.le)⟩ ⟨ci,.inl (ni.trans ci.le)⟩
  obtain ⟨m,bm⟩ := bs
  rcases t.all m with e|e|e|e <;> subst m
  · exact bi bm
  · exact bj bm
  · exact h.relay r t ci (le_of_not_gt bi) (le_of_not_gt bj) bm ni nj pl
  exact h.relay r t.back ci (le_of_not_gt bi) (le_of_not_gt bj) bm ni nj pk

lemma Seat.blocking (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Ready v C j)
    (nl : v l {C} ≤ v l ∅) (pk : v k {C} ≤ v k {B}) (q : v k {x} ≤ v k {B,y})
    (qz : v k {z} ≤ v k {B} ∨ v k {z} ≤ v k {B,y})
    (u : Likes v {B} k ∨ (Likes v {C} j ∧ ∃ d, Likes v {B} d)) :
    v l {z} < v l {x} := by
  by_contra! f
  by_cases ni : Likes v {A,x} i
  · exact h.double r t ni cj nl pk q qz (drop2 (apart r.a r.x0) f)
  by_cases nj : Likes v {A,x} j
  · exact h.double r t.flip nj (.inl ci) nl pk q qz (drop2 (apart r.a r.x0) f)
  rcases u with bk|⟨jc,bs⟩
  · exact h.demand r ⟨t.kl.symm,t.il.symm,t.ik.symm⟩
      (otherHolder t.back (h.pop _ r.x0) (le_of_not_gt ni) (le_of_not_gt nj))
      ⟨bk,.inr q⟩ ⟨ci,.inl ((le_of_not_gt ni).trans ci.le)⟩
  exact nj ((h.hit r t ci jc bs).resolve_left ni)

lemma Seat.strictBlock (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Ready v C j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) (q : v k {x} ≤ v k {B,y}) : v l {z} < v l {x} :=
  h.blocking r t ci cj nl (nk.trans bk.le) q (.inl ((h.lo _ _ r.z0).trans bk.le)) (.inl bk)

lemma Seat.middle (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Ready v C j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) : v k {B,y} ≤ v k {x} ∨ v k {B,y} ≤ v k {z} := by
  by_contra! f
  exact (h.strictBlock r t ci cj nk nl bk f.1.le).not_ge
    (h.strictBlock r.swapZ t ci cj nk nl bk f.2.le).le

lemma Seat.last (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Ready v C j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) (bl : Likes v {B} l ∨ (Likes v {C} j ∧ v l {C} ≤ v l {B})) :
    False := by
  have mk := h.middle r t ci cj nk nl bk
  have ml : v l {B,y} ≤ v l {x} ∨ v l {B,y} ≤ v l {z} := by
    rcases bl with d|⟨d,f⟩
    · exact h.middle r t.back ci cj nl nk d
    by_contra! p
    rcases le_total (v k {x}) (v k {z}) with q|q
    · exact (h.blocking r t.back ci cj nk f p.1.le (.inr p.2.le) (.inr ⟨d,k,bk⟩)).not_ge q
    exact (h.blocking r.swapZ t.back ci cj nk f p.2.le (.inr p.1.le) (.inr ⟨d,k,bk⟩)).not_ge q
  have xz (u : v k {B,y} ≤ v k {x}) (w : v l {B,y} ≤ v l {z}) : False :=
    h.noSplit r t ci cj nk nl (.inr u) (.inr w)
  have zx (u : v k {B,y} ≤ v k {z}) (w : v l {B,y} ≤ v l {x}) : False :=
    h.noSplit r.swapZ t ci cj nk nl (.inr u) (.inr w)
  rcases mk with u|u
  · have w := ml.resolve_right (xz u)
    have d := le_of_not_ge (fun g => zx g w)
    have f := h.strictBlock r.swapZ t ci cj nk nl bk d
    exact xz u (w.trans f.le)
  have w := ml.resolve_left (zx u)
  have d := le_of_not_ge (fun g => xz g w)
  have f := h.strictBlock r t ci cj nk nl bk d
  exact zx u (w.trans f.le)

lemma Seat.high (h : Seat v H A B C) (r : Row H A B C x y z)
    (bm : Many (Likes v {B})) (cm : Many (Likes v {C})) (width : Wide v B C) : False := by
  by_cases both : ∃ i, Likes v {B} i ∧ Likes v {C} i
  · obtain ⟨i,bi,ci⟩ := both
    obtain ⟨j,u,cj⟩ := cm i
    obtain ⟨k,w,bk⟩ := bm i
    have no (d : I) (e : d ≠ i) := h.uncommon r width e.symm bi ci
    have nj : v j {B} ≤ v j ∅ := le_of_not_gt fun g => no j u g cj
    have nk : v k {C} ≤ v k ∅ := le_of_not_gt (no k w bk)
    have f : j ≠ k := by
      rintro rfl
      exact (not_lt_of_ge nj) bk
    obtain ⟨l,t⟩ := (show Trio i j k from ⟨u.symm,w.symm,f⟩).more
    have s : Four i k j l := ⟨t.toTrio.back,t.il,t.kl,t.jl⟩
    by_cases bl : Likes v {B} l
    · exact h.last r t ci (.inl cj) nk (le_of_not_gt (no l t.il.symm bl)) bk (.inl bl)
    by_cases cl : Likes v {C} l
    · exact h.rev.last r.swapB s bi (.inl bk) nj (le_of_not_gt bl) cj (.inl cl)
    rcases le_total (v l {C}) (v l {B}) with q|q
    · exact h.last r t ci (.inl cj) nk (le_of_not_gt cl) bk (.inr ⟨cj,q⟩)
    exact h.rev.last r.swapB s bi (.inl bk) nj (le_of_not_gt bl) cj (.inr ⟨bk,q⟩)
  obtain ⟨i,_,ci⟩ := cm 0
  obtain ⟨j,e,cj⟩ := cm i
  obtain ⟨k,_,bk⟩ := bm 0
  obtain ⟨l,f,bl⟩ := bm k
  have ne {d g} (p : Likes v {C} d) (q : Likes v {B} g) : d ≠ g := by
    rintro rfl
    exact both ⟨_,q,p⟩
  have t : Four i j k l :=
    ⟨⟨e.symm,ne ci bk,ne cj bk⟩,ne ci bl,ne cj bl,f.symm⟩
  exact h.last r t ci (.inl cj) (le_of_not_gt fun d => both ⟨k,bk,d⟩)
    (le_of_not_gt fun d => both ⟨l,bl,d⟩) bk (.inl bl)

lemma Seat.fixed (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j) (bi : Likes v {B} i)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (top : ∀ w, v k {w} ≤ v k {B}) (zx : v l {x} ≤ v l {z}) :
    v l {B} ≤ v l {C} ∧ v l {x} < v l {C,z} := by
  have p : v k {B,y} < v k {x} :=
    lt_of_not_ge fun d => (h.blocking r t ci (.inl cj) nl (top C) d (.inl (top z))
      (.inr ⟨cj,i,bi⟩)).not_ge zx
  have q : v l {z} < v l {B,y} := lt_of_not_ge fun u =>
    h.noSplit r t ci (.inl cj) nk nl (.inr p.le) (.inr u)
  have a : v i {C,z} < v i {B,y} := lt_of_not_ge fun d =>
    h.pivot r t.ik.symm p.le ci d
  refine ⟨?_,lt_of_not_ge (fun d => h.rev.pivot r.swapB.swapY t.il.symm d bi a.le)⟩
  by_contra! d
  exact (h.blocking r t.back ci (.inl cj) nk d.le (zx.trans q.le) (.inr q.le)
    (.inr ⟨cj,i,bi⟩)).not_ge
    (h.blocking r.swapZ t.back ci (.inl cj) nk d.le q.le (.inr (zx.trans q.le))
      (.inr ⟨cj,i,bi⟩)).le

lemma Seat.oriented (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j) (bi : Likes v {B} i)
    (nk : ∀ w, v k {w} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (top : ∀ w, v k {w} ≤ v k {B}) (zx : v l {x} ≤ v l {z}) (zy : v l {y} ≤ v l {z})
    (xy : v k {y} ≤ v k {x}) : False := by
  obtain ⟨p,px⟩ := h.fixed r t ci cj bi (nk C) nl top zx
  have py := (h.fixed r.swapX t ci cj bi (nk C) nl top zy).2
  have u := r.swapB.swapX.swapY
  by_cases fj : Likes v {A,y} j
  · exact h.rev.double u t.flip.back fj (.inl bi) (nk B) p py.le (.inr px.le)
      (drop2 (apart r.a r.y0) xy)
  have fi := (h.hit r.swapX t ci cj ⟨i,bi⟩).resolve_right fj
  by_cases bj : Likes v {B} j
  · exact h.rev.double u t.back fi (.inl bj) (nk B) p py.le (.inr px.le)
      (drop2 (apart r.a r.y0) xy)
  have s : Four i k l j := ⟨⟨t.ik,t.il,t.kl⟩,t.ij,t.jk.symm,t.jl.symm⟩
  exact h.rev.double u s fi (.inr top) (le_of_not_gt bj) p py.le (.inr px.le)
    (single x (le_of_not_gt fj))

lemma Seat.zTop (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j) (bi : Likes v {B} i)
    (nk : ∀ w, v k {w} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (top : ∀ w, v k {w} ≤ v k {B}) (zx : v l {x} ≤ v l {z}) (zy : v l {y} ≤ v l {z}) :
    False := by
  rcases le_total (v k {y}) (v k {x}) with q|q
  · exact h.oriented r t ci cj bi nk nl top zx zy q
  exact h.oriented r.swapX t ci cj bi nk nl top zy zx q

lemma Seat.narrow (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j) (bi : Likes v {B} i)
    (nk : ∀ w, v k {w} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (top : ∀ w, v k {w} ≤ v k {B}) : False := by
  rcases le_total (v l {x}) (v l {y}) with xy|xy
  · rcases le_total (v l {y}) (v l {z}) with yz|yz
    · exact h.zTop r t ci cj bi nk nl top (xy.trans yz) yz
    exact h.zTop r.swapY t ci cj bi nk nl top xy yz
  rcases le_total (v l {x}) (v l {z}) with xz|xz
  · exact h.zTop r t ci cj bi nk nl top xz (xy.trans xz)
  exact h.zTop r.swapZ t ci cj bi nk nl top xz xy

lemma widthThree (t : Trio i j k)
    (ci : Likes v {C} i) (cj : Likes v {C} j) (ck : Likes v {C} k) : Wide v B C := by
  intro a b
  by_cases u : i ≠ a ∧ i ≠ b
  · exact ⟨i,u.1,u.2,.inr ci⟩
  by_cases w : j ≠ a ∧ j ≠ b
  · exact ⟨j,w.1,w.2,.inr cj⟩
  have q : k ≠ a ∧ k ≠ b := by
    have ij := t.ij
    have ik := t.ik
    have jk := t.jk
    grind
  exact ⟨k,q.1,q.2,.inr ck⟩

lemma Seat.threeC (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j) (ck : Likes v {C} k)
    (bi : Likes v {B} i) (top : ∀ w, v l {w} ≤ v l {B}) : False := by
  have w : Wide v B C := widthThree t.toTrio ci cj ck
  have nj : v j {B} ≤ v j ∅ := le_of_not_gt fun bj => h.uncommon r w t.ij bi ci bj cj
  have nk : v k {B} ≤ v k ∅ := le_of_not_gt fun bk => h.uncommon r w t.ik bi ci bk ck
  have s : Four i l j k := ⟨⟨t.il,t.ij,t.jl.symm⟩,t.ik,t.kl.symm,t.jk⟩
  exact h.rev.last r.swapB s bi (.inr top) nj nk cj (.inl ck)

lemma Seat.passive (h : Seat v H A B C) (r : Row H A B C x y z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nl : ∀ w, v l {w} ≤ v l ∅) (top : ∀ w, v l {w} ≤ v l {B})
    (bp : ∃ d, Likes v {B} d) : False := by
  by_cases ck : Likes v {C} k
  · obtain ⟨m,bm⟩ := bp
    rcases t.all m with e|e|e|e <;> subst m
    · exact h.threeC r t ci cj ck bm top
    · exact h.threeC r t.flip cj ci ck bm top
    · exact h.threeC r ⟨t.toTrio.rev,t.kl,t.jl,t.il⟩ ck cj ci bm top
    exact (not_lt_of_ge (nl B)) bm
  by_cases bk : Likes v {B} k
  · exact h.last r t ci (.inl cj) (le_of_not_gt ck) (nl C) bk (.inr ⟨cj,top C⟩)
  obtain ⟨m,bm⟩ := bp
  rcases t.all m with e|e|e|e <;> subst m
  · exact h.narrow r t.back ci cj bm nl (le_of_not_gt ck) top
  · exact h.narrow r t.flip.back cj ci bm nl (le_of_not_gt ck) top
  · exact bk bm
  exact (not_lt_of_ge (nl B)) bm

theorem mark (r : Row H A B C x y z)
    (lo : ∀ i g, g ∉ H → v i {g} ≤ v i ∅) (no : ¬ Solution v)
    (many : ∀ g, g ∉ H → Many (Likes v {A,g}))
    (bq : ∀ g, g ∉ H → ∀ i, v i {B,g} ≤ v i ∅)
    (cq : ∀ g, g ∉ H → ∀ i, v i {C,g} ≤ v i ∅)
    (cm : Many (Likes v {C})) (bp : ∃ i, Likes v {B} i)
    (bo : (∃ i, (∀ k, v i {k} ≤ v i ∅) ∧ (∀ k, v i {k} ≤ v i {B})) ∨
      (Many (Likes v {B}) ∧ (∀ i j, ∃ k, k ≠ i ∧ k ≠ j ∧ (Likes v {B} k ∨ Likes v {C} k)))) :
    False := by
  have h : Seat v H A B C := ⟨⟨lo,no⟩,many,bq,cq⟩
  rcases bo with ⟨l,nl,top⟩|⟨bm,w⟩
  · obtain ⟨i,e,ci⟩ := cm l
    obtain ⟨j,d,cj⟩ := cm i
    have f : j ≠ l := by
      rintro rfl
      exact (not_lt_of_ge (nl C)) cj
    obtain ⟨k,t⟩ := (show Trio i j l from ⟨d.symm,e,f⟩).more
    exact h.passive r t.back ci cj nl top bp
  exact h.high r bm cm w

end EfInactive

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

namespace EfRest
open Finset Ef1SmallPairs EfEnd EfInactive

abbrev RelationE := I → G → Prop
def Off (v : Values) (i : I) := ∀ g, v i {g} ≤ v i ∅
def Best (v : Values) (i : I) (A : G) := ∀ g, v i {g} ≤ v i {A}
def Safe (v : Values) (X : Bag) (i : I) :=
  v i ∅ ≤ v i X ∨ ∀ g, v i {g} ≤ v i X

structure State (v : Values) (H : Bag) (E : RelationE) : Prop extends Frame v H where
  good : ∀ i g, E i g → Likes v {g} i ∨ (Off v i ∧ Best v i g ∧ ∀ x, E i x → x = g)
  mat : ∀ i, ∃ f : G → I, Set.InjOn f H ∧ ∀ g ∈ H, f g ≠ i ∧ E (f g) g
  off : ∃ i, Off v i

variable {v : Values} {H X Y Z : Bag} {E : RelationE}
variable {A B C x y z : G} {i j k l d : I}

lemma Safe.up (p : Safe v X i) (e : v i X ≤ v i Y) : Safe v Y i :=
  p.imp (fun h => h.trans e) (fun h g => (h g).trans e)

lemma Safe.over (p : Safe v X i) (n : ¬Safe v Y i) : v i Y ≤ v i X :=
  le_of_not_ge (fun e => n (p.up e))

lemma Safe.vs (p : Safe v X i) (g : G) : Pass (v i) X {g} :=
  p.elim (drop1 _) (fun h => .inl (h g))

lemma Safe.low (p : Safe v X i) (e : v i {x} ≤ v i ∅) : v i {x} ≤ v i X :=
  p.elim (fun q => e.trans q) (fun q => q x)

lemma asleep (e : Off v i) (h : Likes v {A} i) : False := h.not_ge (e A)

lemma shift (t : Four i j k l) : Four i k j l :=
  ⟨t.toTrio.back,t.il,t.kl,t.jl⟩

lemma reorder (t : Four i j k l) : Four k l i j :=
  ⟨⟨t.kl,t.ik.symm,t.il.symm⟩,t.jk.symm,t.jl.symm,t.ij⟩

lemma narrow (t : Four i j k l) (u : i ≠ d) (w : j ≠ d) : d = k ∨ d = l := by
  rcases t.all d with e|e|e|e
  · exact (u e.symm).elim
  · exact (w e.symm).elim
  · exact .inl e
  exact .inr e

namespace State
variable (h : State v H E)
include h

lemma pairs (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Good (v i) {A,x} {B,y} {C} {z}) (hj : Good (v j) {B,y} {A,x} {C} {z})
    (hk : Good (v k) {C} {A,x} {B,y} {z}) (hl : Good (v l) {z} {A,x} {B,y} {C}) : False :=
  h.play (shift s) r.two ⟨hi.2.1,hi.1,hi.2.2⟩ hk hj ⟨hl.1,hl.2.2,hl.2.1⟩

lemma safe (p : E i A) : Safe v {A} i :=
  (h.good _ _ p).elim (fun q => .inl q.le) (fun q => .inr q.2.1)

lemma whenOn (a : ¬Off v i) (p : E i A) : Likes v {A} i :=
  (h.good _ _ p).resolve_right (fun q => a q.1)

lemma whenOff (a : Off v i) (p : E i A) : Best v i A ∧ ∀ x, E i x → x = A :=
  ((h.good _ _ p).resolve_left (asleep a)).2

lemma several (ha : A ∈ H) (i : I) : ∃ j, j ≠ i ∧ E j A := by
  obtain ⟨f,_,hf⟩ := h.mat i
  exact ⟨_,hf A ha⟩

lemma duo (ha : A ∈ H) (hb : B ∈ H) (e : A ≠ B) (i : I) :
    ∃ j k, Trio i j k ∧ E j A ∧ E k B := by
  obtain ⟨f,inj,hf⟩ := h.mat i
  exact ⟨f A,f B,⟨(hf A ha).1.symm,(hf B hb).1.symm,fun q => e (inj ha hb q)⟩,
    (hf A ha).2,(hf B hb).2⟩

lemma unionE (ha : A ∈ H) (hb : B ∈ H) (e : A ≠ B) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (E k A ∨ E k B) := by
  obtain ⟨a,b,t,qa,qb⟩ := h.duo ha hb e i
  by_cases d : a = j
  · exact ⟨b,t.ik.symm,d ▸ t.jk.symm,.inr qb⟩
  exact ⟨a,t.ij.symm,d,.inl qa⟩

lemma triE (r : Row H A B C x y z) (l : I) :
    ∃ i j k, Four i j k l ∧ E i A ∧ E j B ∧ E k C := by
  obtain ⟨f,inj,hf⟩ := h.mat l
  exact ⟨f A,f B,f C,⟨⟨fun e => r.ab (inj r.a r.b e),fun e => r.ac (inj r.a r.c e),
    fun e => r.bc (inj r.b r.c e)⟩,(hf A r.a).1,(hf B r.b).1,(hf C r.c).1⟩,
    (hf A r.a).2,(hf B r.b).2,(hf C r.c).2⟩

lemma splitE (r : Row H A B C x y z) (e : i ≠ j) :
    ∃ a b c, Row H a b c x y z ∧ E i a ∧ E j b := by
  obtain ⟨d,l,t⟩ := moreFour e
  obtain ⟨p,q,w,s,pa,qb,wc⟩ := h.triE r l
  have step {p q w : I} {A B C : G} (u : Row H A B C x y z) (f : Four p q w l)
      (a : E p A) (b : E q B) (c : E w C) (ip : i = p) :
      ∃ a b c, Row H a b c x y z ∧ E i a ∧ E j b := by
    rcases f.all j with eq|eq|eq|eq
    · exact (e (ip.trans eq.symm)).elim
    · exact ⟨_,_,_,u,ip.symm ▸ a,eq.symm ▸ b⟩
    · exact ⟨_,_,_,u.swapB,ip.symm ▸ a,eq.symm ▸ c⟩
    exact (t.jl eq).elim
  rcases s.all i with f|f|f|f
  · exact step r s pa qb wc f
  · exact step r.swapA s.flip qb pa wc f
  · exact step r.swapB.swapA (shift s).flip wc pa qb f
  exact (t.il f).elim

lemma uniqueOff (r : Row H A B C x y z) (e : i ≠ j)
    (a : Off v i) (b : Off v j) (p : E i A) (q : E j A) : False := by
  obtain ⟨_,_,_,s,u,w⟩ := h.splitE r e
  exact s.ab (((h.whenOff a p).2 _ u).trans ((h.whenOff b q).2 _ w).symm)

lemma supporter (r : Row H A B C x y z) : ∃ i, Likes v {A} i := by
  obtain ⟨i,_,p⟩ := h.several r.a 0
  obtain ⟨j,e,q⟩ := h.several r.a i
  rcases h.good _ _ p with u|u
  · exact ⟨i,u⟩
  rcases h.good _ _ q with w|w
  · exact ⟨j,w⟩
  exact (h.uniqueOff r e w.1 u.1 q p).elim

lemma triad (r : Row H A B C x y z) (l : I) :
    ∃ i j k, Four i j k l ∧ Safe v {A} i ∧ Safe v {B} j ∧ Safe v {C} k := by
  obtain ⟨i,j,k,t,a,b,c⟩ := h.triE r l
  exact ⟨i,j,k,t,h.safe a,h.safe b,h.safe c⟩

lemma severalSafe (a : A ∈ H) (i : I) : ∃ j, j ≠ i ∧ Safe v {A} j := by
  obtain ⟨j,e,p⟩ := h.several a i
  exact ⟨j,e,h.safe p⟩

lemma unionSafe (a : A ∈ H) (b : B ∈ H) (e : A ≠ B) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (Safe v {A} k ∨ Safe v {B} k) := by
  obtain ⟨k,p,q,u⟩ := h.unionE a b e i j
  exact ⟨k,p,q,u.imp (fun f => h.safe f) (fun f => h.safe f)⟩

lemma promote (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Safe v {A} i) (hj : Safe v {B} j) (hk : Safe v {C} k)
    (hl : Safe v {x,y} l) (hb : v i {B} ≤ v i {A}) (hc : v i {C} ≤ v i {A}) :
    v i {A} < v i {x,y} := by
  apply lt_of_not_ge
  intro u
  have az := apart r.a r.z0
  exact h.play s r.doubleLL
    ⟨take2 az hb,take2 az hc,take2 az u⟩
    ⟨drop2 az (hj.low (h.lo _ _ r.z0)),hj.vs _,drop2 r.xy (hj.low (h.lo _ _ r.y0))⟩
    ⟨drop2 az (hk.low (h.lo _ _ r.z0)),hk.vs _,drop2 r.xy (hk.low (h.lo _ _ r.y0))⟩
    ⟨drop2 az (hl.low (h.lo _ _ r.z0)),hl.vs _,hl.vs _⟩

lemma duoSafe (a : A ∈ H) (b : B ∈ H) (e : A ≠ B) (i : I) :
    ∃ j k, Trio i j k ∧ Safe v {A} j ∧ Safe v {B} k := by
  obtain ⟨j,k,s,p,q⟩ := h.duo a b e i
  exact ⟨j,k,s,h.safe p,h.safe q⟩

lemma crossLL (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Safe v {B} i) (hj : Safe v {C} j) (hk : Safe v {A} k)
    (hl : Safe v {x,y} l) (hb : v i {B} ≤ v i {A}) (hc : v i {C} ≤ v i {A}) :
    v i {A} < v i {x,y} := by
  have ha : Safe v {A} i := hi.up hb
  by_cases kb : Safe v {B} k
  · exact h.promote r (show Four i k j l from ⟨⟨s.ik,s.ij,s.jk.symm⟩,s.il,s.kl,s.jl⟩) ha kb hj hl hb hc
  have kb' := hk.over kb
  by_cases jb : Safe v {B} j
  · by_cases kc : Safe v {C} k
    · exact h.promote r s ha jb kc hl hb hc
    have pk : Safe v {x,y} k := hk.up (h.promote r (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) hk hi hj hl kb' (hk.over kc)).le
    obtain ⟨a,ai,aj,hu⟩ := h.unionSafe r.b r.c r.bc i j
    have ll : Safe v {B} l ∨ Safe v {C} l := by
      rcases s.all a with u|u|u|u <;> subst a
      · exact (ai rfl).elim
      · exact (aj rfl).elim
      · exact (hu.elim kb kc).elim
      exact hu
    rcases ll with lb|lc
    · exact h.promote r (show Four i l j k from ⟨⟨s.il,s.ij,s.jl.symm⟩,s.ik,s.kl.symm,s.jk⟩) ha lb hj pk hb hc
    exact h.promote r (show Four i j l k from ⟨⟨s.ij,s.il,s.jl⟩,s.ik,s.jk,s.kl.symm⟩) ha jb lc pk hb hc
  obtain ⟨a,ai,ab⟩ := h.severalSafe r.b i
  have lb : Safe v {B} l := by
    rcases s.all a with u|u|u|u <;> subst a
    · exact (ai rfl).elim
    · exact (jb ab).elim
    · exact (kb ab).elim
    exact ab
  by_cases pk : Safe v {x,y} k
  · exact h.promote r (show Four i l j k from ⟨⟨s.il,s.ij,s.jl.symm⟩,s.ik,s.kl.symm,s.jk⟩) ha lb hj pk hb hc
  have ac : v k {A} ≤ v k {C} := le_of_not_ge fun u =>
    pk (hk.up (h.promote r (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) hk hi hj hl kb' u).le)
  have kc : Safe v {C} k := hk.up ac
  have ca : v j {A} ≤ v j {C} := by
    by_contra! hu
    exact pk (kc.up (h.promote r.swapA.swapB.swapA (show Four k i j l from ⟨⟨s.ik.symm,s.jk.symm,s.ij⟩,s.kl,s.il,s.jl⟩) kc hi (hj.up hu.le) hl
      (kb'.trans ac) ac).le)
  have pj : Safe v {x,y} j := hj.up (h.promote r.swapA.swapB.swapA (show Four j i k l from ⟨⟨s.ij.symm,s.jk,s.ik⟩,s.jl,s.il,s.kl⟩) hj hi hk hl
    (hj.over jb) ca).le
  exact h.promote r (show Four i l k j from ⟨⟨s.il,s.ik,s.kl.symm⟩,s.ij,s.jl.symm,s.jk.symm⟩) ha lb kc pj hb hc

lemma promoteAll (r : Row H A B C x y z) (s : Four i j k l)
    (hi : Safe v {A} i) (hj : Safe v {B} j) (hk : Safe v {C} k) (hl : Safe v {x,y} l) :
    v i {A} < v i {x,y} ∧ v i {B} < v i {x,y} ∧ v i {C} < v i {x,y} := by
  rcases le_total (v i {B}) (v i {C}) with bc|cb
  · rcases le_total (v i {A}) (v i {C}) with ac|ca
    · have hu := h.crossLL r.swapB.swapA s hi hj hk hl ac bc
      exact ⟨ac.trans_lt hu,bc.trans_lt hu,hu⟩
    have hu := h.promote r s hi hj hk hl (bc.trans ca) ca
    exact ⟨hu,(bc.trans ca).trans_lt hu,ca.trans_lt hu⟩
  rcases le_total (v i {A}) (v i {B}) with ab|ba
  · have hu := h.crossLL r.swapA (show Four i k j l from ⟨⟨s.ik,s.ij,s.jk.symm⟩,s.il,s.kl,s.jl⟩) hi hk hj hl ab cb
    exact ⟨ab.trans_lt hu,hu,cb.trans_lt hu⟩
  have hu := h.promote r s hi hj hk hl ba (cb.trans ba)
  exact ⟨hu,ba.trans_lt hu,(cb.trans ba).trans_lt hu⟩


lemma allLL (r : Row H A B C x y z) (hl : Safe v {x,y} l) (a : I) : Safe v {x,y} a := by
  obtain ⟨i,j,k,s,hi,hj,hk⟩ := h.triad r l
  rcases s.all a with u|u|u|u <;> subst a
  · exact hi.up (h.promoteAll r s hi hj hk hl).1.le
  · exact hj.up (h.promoteAll r.swapA s.flip hj hi hk hl).1.le
  · have t : Four k i j l := ⟨s.toTrio.rot.rot,s.kl,s.il,s.jl⟩
    exact hk.up (h.promoteAll r.swapB.swapA t hk hi hj hl).1.le
  exact hl

lemma spread (r : Row H A B C x y z)
    (hl : Safe v {x,y} l) : ∃ a, Safe v {x,z} a := by
  by_contra n
  have hu (a : I) : ¬ Safe v {x,z} a := fun p => n ⟨a,p⟩
  obtain ⟨i,j,k,s,hi,hj,hk⟩ := h.triad r l
  obtain ⟨aa,ab,ac⟩ := h.promoteAll r s hi hj hk hl
  obtain ⟨u,w,b,t,ha,hb,hc⟩ := h.triad r i
  have q : Four i u w b := ⟨⟨t.il.symm,t.jl.symm,t.ij⟩,t.kl.symm,t.ik,t.jk⟩
  exact h.play q r.tripleLL
    ⟨take3 r.xz r.yz aa.le,take3 r.xz r.yz ab.le,take3 r.xz r.yz ac.le⟩
    ⟨dropMid r.xy r.yz (ha.over (hu u)),ha.vs _,ha.vs _⟩
    ⟨dropMid r.xy r.yz (hb.over (hu w)),hb.vs _,hb.vs _⟩
    ⟨dropMid r.xy r.yz (hc.over (hu b)),hc.vs _,hc.vs _⟩

lemma quietLL (r : Row H A B C x y z)
    (hl : Safe v {x,y} l) (i : I) : ¬ Safe v {A,z} i := by
  intro hi
  obtain ⟨j,k,t,hj,hk⟩ := h.duoSafe r.b r.c r.bc i
  obtain ⟨a,u⟩ := t.more
  have pa := h.allLL r hl a
  have az := apart r.a r.z0
  exact h.play u r.doubleLL
    ⟨hi.vs _,hi.vs _,drop2 r.xy (hi.low (h.lo _ _ r.y0))⟩
    ⟨drop2 az (hj.low (h.lo _ _ r.z0)),hj.vs _,drop2 r.xy (hj.low (h.lo _ _ r.y0))⟩
    ⟨drop2 az (hk.low (h.lo _ _ r.z0)),hk.vs _,drop2 r.xy (hk.low (h.lo _ _ r.y0))⟩
    ⟨drop2 az (pa.low (h.lo _ _ r.z0)),pa.vs _,pa.vs _⟩

end State

def Reach (v : Values) (H : Bag) (A B C : G) : Prop :=
  ∀ {x y z}, Row H A B C x y z → Active v A x ∨ Active v B y

lemma improve (r : Row H A B C x y z) (hi : Likes v {A} i) (hj : Likes v {B} j) :
    ∃ a b c, Row H a b c x y z ∧ Likes v {a} i ∧ Likes v {b} j ∧
      v i {c} ≤ v i {a} ∧ v j {c} ≤ v j {b} := by
  classical
  let S : Finset (G × G × G) := univ.filter fun p => Row H p.1 p.2.1 p.2.2 x y z ∧
    Likes v {p.1} i ∧ Likes v {p.2.1} j
  have ne : S.Nonempty := ⟨(A,B,C),mem_filter.mpr ⟨mem_univ _,r,hi,hj⟩⟩
  obtain ⟨⟨a,b,c⟩,p,m⟩ := exists_max_image S (fun u => v i {u.1} + v j {u.2.1}) ne
  obtain ⟨q,ha,hb⟩ : Row H a b c x y z ∧ Likes v {a} i ∧ Likes v {b} j :=
    (mem_filter.mp p).2
  refine ⟨a,b,c,q,ha,hb,le_of_not_gt ?_,le_of_not_gt ?_⟩
  · intro e
    have step : v i {c} + v j {b} ≤ v i {a} + v j {b} :=
      m (c,b,a) (mem_filter.mpr ⟨mem_univ _,q.swapB.swapA.swapB,ha.trans e,hb⟩)
    linarith only [e,step]
  intro e
  have step : v i {a} + v j {c} ≤ v i {a} + v j {b} :=
    m (a,c,b) (mem_filter.mpr ⟨mem_univ _,q.swapB,ha,hb.trans e⟩)
  linarith only [e,step]

lemma inactiveSlot (r : Row H A B C x y z) (a : v i {A,x} ≤ v i ∅)
    (b : v i {B,y} ≤ v i ∅) (c : v i {C} ≤ v i ∅) : Good (v i) {z} {A,x} {B,y} {C} :=
  ⟨single _ a,single _ b,single _ c⟩

namespace State
variable (h : State v H E)
include h

lemma twoQuiet (r : Row H A B C x y z) (s : Four i j k l)
    (a : ∀ d, v d {A,x} ≤ v d ∅) (b : ∀ d, v d {B,y} ≤ v d ∅)
    (c : v l {C} ≤ v l ∅) (hi : Good (v i) {A,x} {B,y} {C} {z})
    (hj : Good (v j) {B,y} {A,x} {C} {z}) : False :=
  h.pairs r s hi hj ⟨single _ (a k),single _ (b k),single _ (h.lo k _ r.z0)⟩
    (inactiveSlot r (a l) (b l) c)

lemma reachTwo (s : Four i j k l) (hi : Likes v {A} i) (hj : Likes v {B} j)
    (ci : v i {C} ≤ v i {A}) (cj : v j {C} ≤ v j {B}) (nl : Off v l) :
    Reach v H A B C := by
  intro x y z r
  by_contra e0
  have bad := not_or.mp e0
  have a (d) : v d {A,x} ≤ v d ∅ := le_of_not_gt (fun e => bad.1 ⟨d,e⟩)
  have b (d) : v d {B,y} ≤ v d ∅ := le_of_not_gt (fun e => bad.2 ⟨d,e⟩)
  have ax := apart r.a r.x0
  have by' := apart r.b r.y0
  exact h.twoQuiet r s a b (nl _)
    ⟨take2 ax ((b i).trans hi.le),take2 ax ci,take2 ax ((h.lo _ _ r.z0).trans hi.le)⟩
    ⟨take2 by' ((a j).trans hj.le),take2 by' cj,take2 by' ((h.lo _ _ r.z0).trans hj.le)⟩

lemma reachOne (s : Four i j k l) (ha : Likes v {A} i) (hb : Likes v {B} i)
    (ca : v i {C} ≤ v i {A}) (cb : v i {C} ≤ v i {B})
    (top : Best v j B) (nl : Off v l) : Reach v H A B C := by
  intro x y z r
  by_contra e0
  have bad := not_or.mp e0
  have a (d) : v d {A,x} ≤ v d ∅ := le_of_not_gt (fun e => bad.1 ⟨d,e⟩)
  have b (d) : v d {B,y} ≤ v d ∅ := le_of_not_gt (fun e => bad.2 ⟨d,e⟩)
  have ax := apart r.a r.x0
  have by' := apart r.b r.y0
  rcases le_total (v j {A,x}) (v j {B}) with e|e
  · exact h.twoQuiet r s a b (nl _)
      ⟨take2 ax ((b i).trans ha.le),take2 ax ca,take2 ax ((h.lo _ _ r.z0).trans ha.le)⟩
      ⟨take2 by' e,take2 by' (top _),take2 by' (top _)⟩
  exact h.twoQuiet r s.flip a b (nl _)
    ⟨drop2 by' ((top _).trans e),.inl ((top _).trans e),.inl ((top _).trans e)⟩
    ⟨take2 by' ((a i).trans hb.le),take2 by' cb,take2 by' ((h.lo _ _ r.z0).trans hb.le)⟩

lemma reach (r : Row H A B C x y z) :
    ∃ a b c, Row H a b c x y z ∧ Reach v H a b c := by
  obtain ⟨i,hi⟩ := h.supporter r
  have ai : ¬Off v i := fun q => asleep q hi
  by_cases e : ∃ j, j ≠ i ∧ ¬Off v j
  · obtain ⟨j,ji,aj⟩ := e
    obtain ⟨l,nl⟩ := h.off
    have t : Trio i j l := ⟨ji.symm,fun f => ai (f.symm ▸ nl),fun f => aj (f.symm ▸ nl)⟩
    obtain ⟨k,s⟩ := t.more
    obtain ⟨_,_,_,u,p,q⟩ := h.splitE r ji.symm
    obtain ⟨a,b,c,w,a1,b1,a2,b2⟩ := improve u (h.whenOn ai p) (h.whenOn aj q)
    exact ⟨a,b,c,w,h.reachTwo s.back a1 b1 a2 b2 nl⟩
  have cold (j) (ne : j ≠ i) : Off v j := by
    by_contra g
    exact e ⟨j,ne,g⟩
  obtain ⟨d,hb⟩ := h.supporter r.swapA
  have di : d = i := by
    by_contra f
    exact asleep (cold d f) hb
  subst d
  obtain ⟨a,b,c,w,a1,b1,a2,b2⟩ := improve r hi hb
  obtain ⟨j,ji,p⟩ := h.several w.b i
  obtain ⟨k,l,s⟩ := moreFour ji.symm
  exact ⟨a,b,c,w,h.reachOne s a1 b1 a2 b2 (h.whenOff (cold j ji) p).1 (cold l s.il.symm)⟩

lemma lowPair (r : Row H A B C x y z) (l : I) : ¬ Safe v {x,y} l := by
  intro hl
  obtain ⟨a,b,c,u,p⟩ := h.reach r
  obtain ⟨d,w⟩ := h.spread u hl
  rcases p u.swapZ with ⟨i,q⟩|⟨i,q⟩
  · exact h.quietLL u hl i (.inl q.le)
  exact h.quietLL u.swapA.swapY w i (.inl q.le)

lemma lowTriple (r : Row H A B C x y z) (p : Safe v X i) :
    Pass (v i) X {A,x,z} :=
  drop3 (apart r.a r.x0) (apart r.a r.z0) (p.over (h.lowPair r.swapY i))

lemma left (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Lead v {A,x} {B,y} {C} i) (hj : Likes v {B,y} j)
    (hk : Safe v {C} k) : False :=
  h.play3 t r.left (keep3 (apart r.a r.z0) r.xz hi)
    ⟨h.lowTriple r (.inl hj.le),drop1 C hj.le,.inl hj.le⟩
    ⟨h.lowTriple r hk,drop2 (apart r.b r.y0) (hk.low (h.lo _ _ r.y0)),single _ le_rfl⟩
    (fun _ => ⟨h.lowTriple r (.inl le_rfl),h.soft r.b r.y0 le_rfl,drop1 C le_rfl⟩)

lemma distinct (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) (hk : Likes v {C} k) : False := by
  rcases winner t hi hj hk with ⟨a,b,c,s,q,u,w⟩|⟨a,b,c,s,q,u,w⟩|⟨a,b,c,s,q,u,w⟩
  · exact h.left r s q u (.inl w.le)
  · exact h.left r.swapA.swapX s q u (.inl w.le)
  exact h.three r s.rot (h.pos r.b r.c r.y0 r.z0 u.le)
    (h.pos r.a r.c r.x0 r.z0 w.le) (keep2 (apart r.c r.z0) q)

lemma outsider (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) : v k {A,x} ≤ v k ∅ := by
  apply le_of_not_gt
  intro hk
  have ci : v i {C} ≤ v i ∅ := le_of_not_gt (h.distinct r t.rev hk hj)
  have ck : v k {C} ≤ v k ∅ := le_of_not_gt (h.distinct r t hi hj)
  obtain ⟨d,hd⟩ := h.supporter r.swapB.swapA
  have dj : d = j := by
    by_contra e
    have di : d ≠ i := by
      rintro rfl
      exact hd.not_ge ci
    exact h.distinct r ⟨t.ij,di.symm,(Ne.symm e)⟩ hi hj hd
  subst d
  have yi : v i {B,y} ≤ v i ∅ := le_of_not_gt fun g =>
    h.distinct r t.rot.rot hk g hd
  have yk : v k {B,y} ≤ v k ∅ := le_of_not_gt fun g =>
    h.distinct r t.back hi g hd
  obtain ⟨a,aj,hc⟩ := h.severalSafe r.c j
  by_cases e : a = i
  · subst a
    exact h.left r t.rev ⟨hk,yk.trans hk.le,ck.trans hk.le⟩ hj hc
  exact h.left r ⟨t.ij,(Ne.symm e),aj.symm⟩ ⟨hi,yi.trans hi.le,ci.trans hi.le⟩ hj hc

lemma noPair (r : Row H A B C x y z) (e : i ≠ j)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) : False := by
  obtain ⟨k,l,t⟩ := moreFour e
  have u := t.toTrio
  have w := t.back.toTrio
  exact h.pairs r t
    ⟨h.soft r.b r.y0 hi.le,drop1 _ hi.le,drop1 _ hi.le⟩
    ⟨h.soft r.a r.x0 hj.le,drop1 _ hj.le,drop1 _ hj.le⟩
    ⟨single _ (h.outsider r u hi hj),single _ (h.outsider r.swapA.swapX u.flip hj hi),
      single _ (h.lo k _ r.z0)⟩
    (inactiveSlot r (h.outsider r w hi hj) (h.outsider r.swapA.swapX w.flip hj hi)
      (le_of_not_gt (h.distinct r w hi hj)))

lemma along (r : Row H A B C x y z) (hi : Likes v {A,x} i)
    (e : j ≠ i) : v j {B,y} ≤ v j ∅ :=
  le_of_not_gt (h.noPair r e.symm hi)

lemma alone (r : Row H A B C x y z) (hi : Likes v {A,x} i)
    (p : ∀ d, d ≠ i → v d {A,x} ≤ v d ∅) (e : j ≠ i)
    (hb : Likes v {B} j) (bc : v j {C} ≤ v j {B}) : False := by
  have a := apart r.b r.y0
  have q {d : I} (f : d ≠ i) : v d {B,y} ≤ v d ∅ := h.along r hi f
  by_cases g : ∃ k, Trio i j k ∧ Likes v {C} k
  · obtain ⟨k,t,c⟩ := g
    exact h.three r t (h.pos r.b r.c r.y0 r.z0 hi.le)
      (keep2 a ⟨hb,(p j e).trans hb.le,(h.along r.swapB.swapY hi e).trans hb.le⟩)
      (keep2 (apart r.c r.z0) ⟨c,(p k t.ik.symm).trans c.le,(q t.ik.symm).trans c.le⟩)
  obtain ⟨k,l,t⟩ := moreFour e.symm
  have cl : v l {C} ≤ v l ∅ := le_of_not_gt (fun b => g ⟨l,t.back.toTrio,b⟩)
  exact h.pairs r t
    ⟨h.soft r.b r.y0 hi.le,drop1 _ hi.le,drop1 _ hi.le⟩
    ⟨take2 a ((p j e).trans hb.le),take2 a bc,take2 a ((h.lo _ _ r.z0).trans hb.le)⟩
    ⟨single _ (p k t.ik.symm),single _ (q t.ik.symm),single _ (h.lo _ _ r.z0)⟩
    (inactiveSlot r (p l t.il.symm) (q t.il.symm) cl)

lemma sole (r : Row H A B C x y z) (hi : Likes v {A,x} i)
    (p : ∀ d, d ≠ i → v d {A,x} ≤ v d ∅) (e : j ≠ i) (hb : Likes v {B} j) : False := by
  rcases le_total (v j {C}) (v j {B}) with g|g
  · exact h.alone r hi p e hb g
  exact h.alone r.swapB.swapY hi p e (hb.trans_le g) g

lemma cross (r : Row H A B C x y z) (a : Active v A x) : ¬ Active v B y := by
  obtain ⟨i,hi⟩ := a
  rintro ⟨j,hj⟩
  have e : i = j := by
    by_contra q
    exact h.noPair r q hi hj
  subst j
  have p (d) (e : d ≠ i) : v d {A,x} ≤ v d ∅ := h.along r.swapA.swapX hj e
  have q (d) (e : d ≠ i) : v d {B,y} ≤ v d ∅ := h.along r hi e
  obtain ⟨j,ji,b⟩ := h.several r.b i
  rcases h.good j B b with u|u
  · exact h.sole r hi p ji u
  have top := u.2.1
  obtain ⟨k,l,t⟩ := moreFour ji.symm
  have cl : v l {C} ≤ v l ∅ := le_of_not_gt (h.sole r.swapB.swapY hi p t.il.symm)
  have ck : Good (v k) {C} {A,x} {B,y} {z} :=
    ⟨single _ (p k t.ik.symm),single _ (q k t.ik.symm),single _ (h.lo k _ r.z0)⟩
  have sl := inactiveSlot r (p l t.il.symm) (q l t.il.symm) cl
  have by' := apart r.b r.y0
  rcases le_total (v j {A,x}) (v j {B}) with g|g
  · exact h.pairs r t
      ⟨h.soft r.b r.y0 hi.le,drop1 _ hi.le,drop1 _ hi.le⟩
      ⟨take2 by' g,take2 by' (top _),take2 by' (top _)⟩ ck sl
  exact h.pairs r t.flip
    ⟨drop2 by' ((top _).trans g),.inl ((top _).trans g),.inl ((top _).trans g)⟩
    ⟨h.soft r.a r.x0 hj.le,drop1 _ hj.le,drop1 _ hj.le⟩ ck sl

end State

structure Center (v : Values) (H : Bag) (A B C : G) : Prop where
  hot : ∀ g, g ∉ H → Active v A g
  bq : ∀ g, g ∉ H → ∀ i, v i {B,g} ≤ v i ∅
  cq : ∀ g, g ∉ H → ∀ i, v i {C,g} ≤ v i ∅

lemma Center.rev (c : Center v H A B C) : Center v H A C B :=
  ⟨c.hot,c.cq,c.bq⟩

lemma missing (r : Row H A B C x y z) {g : G} (n : g ∉ H) :
    g = x ∨ g = y ∨ g = z := by
  rcases r.all g with e|e|e|e
  · exact (n (e.symm ▸ r.a)).elim
  · exact (n (e.symm ▸ r.b)).elim
  · exact (n (e.symm ▸ r.c)).elim
  exact e

namespace State
variable (h : State v H E)
include h

lemma quiet (r : Row H A B C x y z) (p : ∀ g, g ∉ H → Active v A g) :
    ∀ g, g ∉ H → ∀ i, v i {B,g} ≤ v i ∅ := by
  intro g n i
  apply le_of_not_gt
  intro w
  rcases missing r n with e|e|e <;> subst g
  · exact h.cross r.swapX (p _ r.y0) ⟨i,w⟩
  · exact h.cross r (p _ r.x0) ⟨i,w⟩
  exact h.cross r.swapY (p _ r.x0) ⟨i,w⟩

lemma center (r : Row H A B C x y z) (p : Reach v H A B C) (a : Active v A x) :
    Center v H A B C := by
  have all (g) (n : g ∉ H) : Active v A g := by
    rcases missing r n with e|e|e <;> subst g
    · exact a
    · exact (p r.swapX.swapY).resolve_right (h.cross r.swapY a)
    exact (p r.swapZ).resolve_right (h.cross r a)
  exact ⟨all,h.quiet r all,h.quiet r.swapB all⟩

lemma star (r : Row H A B C x y z) :
    ∃ a b c u w, Row H a b c u w z ∧ Center v H a b c := by
  obtain ⟨a,b,c,s,p⟩ := h.reach r
  rcases p s with t|t
  · exact ⟨a,b,c,x,y,s,h.center s p t⟩
  have q : Reach v H b a c := by
    intro u w f g
    exact (p g.swapA.swapX).symm
  exact ⟨b,a,c,y,x,s.swapA.swapX,h.center s.swapA.swapX q t⟩

lemma noTallAt (r : Row H A B C x y z) (c : Center v H A B C) (s : Four i j k l)
    (p : Best v i B) (q : Off v j) (bk : Likes v {B} k)
    (w : v j {y} ≤ v j {z}) : v i {C,x} < v i {B} := by
  apply lt_of_not_ge
  intro e
  have ax := apart r.a r.y0
  have by' := apart r.b r.y0
  have cx := apart r.c r.x0
  have top (g) := (p g).trans e
  have f : Four i k l j := (shift s).back
  rcases le_total (v k {A}) (v k {B}) with g|g
  · exact h.pairs r.swapB.swapA.swapB f
      ⟨drop2 by' (top _),.inl (top _),.inl (top _)⟩
      ⟨take2 by' ((c.cq _ r.x0 k).trans bk.le),take2 by' g,
        take2 by' ((h.lo _ _ r.z0).trans bk.le)⟩
      ⟨single _ (c.cq _ r.x0 _),single _ (c.bq _ r.y0 _),single _ (h.lo _ _ r.z0)⟩
      ⟨single _ (c.cq _ r.x0 _),single _ (c.bq _ r.y0 _),single _ (q _)⟩
  have ak := bk.le.trans g
  have gi : Good (v i) {C,x} {A,y} {B} {z} :=
    ⟨drop2 ax (top _),.inl (top _),.inl (top _)⟩
  have gj : Good (v j) {z} {C,x} {A,y} {B} :=
    ⟨single _ (c.cq _ r.x0 _),drop2 ax w,single _ (q _)⟩
  rcases le_total (v l {A,y}) (v l ∅) with v0|v0
  · exact h.pairs r.swapB.swapA f gi
      ⟨take2 ax ((c.cq _ r.x0 _).trans ak),take2 ax g,take2 ax ((h.lo _ _ r.z0).trans ak)⟩
      ⟨single _ (c.cq _ r.x0 _),single _ v0,single _ (h.lo _ _ r.z0)⟩ gj
  exact h.pairs r.swapB.swapA (shift f) gi
    ⟨h.soft r.c r.x0 v0,drop1 _ v0,drop1 _ v0⟩
    ⟨h.soft r.c r.x0 bk.le,h.soft r.a r.y0 bk.le,drop1 _ bk.le⟩ gj

end State

structure Backers (v : Values) (H : Bag) (A B C : G) (i j k l : I) : Prop where
  ctr : Center v H A B C
  s : Four i j k l
  pi : Off v i
  pj : Off v j
  ti : Best v i B
  tj : Best v j C

lemma Backers.rev (f : Backers v H A B C i j k l) : Backers v H A C B j i k l :=
  ⟨f.ctr.rev,f.s.flip,f.pj,f.pi,f.tj,f.ti⟩
lemma Backers.turn (f : Backers v H A B C i j k l) : Backers v H A B C i j l k :=
  ⟨f.ctr,f.s.back,f.pi,f.pj,f.ti,f.tj⟩

namespace State
variable (h : State v H E)
include h

lemma likesB (r : Row H A B C x y z) (f : Backers v H A B C i j k l) :
    Likes v {B} k ∨ Likes v {B} l := by
  obtain ⟨d,b⟩ := h.supporter r.swapA
  rcases f.s.all d with e|e|e|e <;> subst d
  · exact (asleep f.pi b).elim
  · exact (asleep f.pj b).elim
  · exact .inl b
  exact .inr b

lemma noTall (r : Row H A B C x y z) (f : Backers v H A B C i j k l) :
    v i {C,x} ≤ v i {B} := by
  rcases le_total (v j {y}) (v j {z}) with w|w
  · rcases h.likesB r f with b|b
    · exact (h.noTallAt r f.ctr f.s f.ti f.pj b w).le
    exact (h.noTallAt r f.ctr f.s.back f.ti f.pj b w).le
  rcases h.likesB r f with b|b
  · exact (h.noTallAt r.swapY f.ctr f.s f.ti f.pj b w).le
  exact (h.noTallAt r.swapY f.ctr f.s.back f.ti f.pj b w).le

lemma likesA (r : Row H A B C x y z) (f : Backers v H A B C i j k l) : Likes v {A} k := by
  apply lt_of_not_ge
  intro n
  have bx := apart r.b r.x0
  have cy := apart r.c r.y0
  exact h.pairs r.swapA.swapB f.s.back
    ⟨take2 bx (h.noTall r.swapX f),take2 bx (f.ti _),take2 bx (f.ti _)⟩
    ⟨take2 cy (h.noTall r.swapB f.rev),take2 cy (f.tj _),take2 cy (f.tj _)⟩
    ⟨single _ (f.ctr.bq _ r.x0 _),single _ (f.ctr.cq _ r.y0 _),single _ (h.lo _ _ r.z0)⟩
    ⟨single _ (f.ctr.bq _ r.x0 _),single _ (f.ctr.cq _ r.y0 _),single _ n⟩

lemma topA (r : Row H A B C x y z) (f : Backers v H A B C i j k l) :
    v k {C} ≤ v k {A} := by
  apply le_of_not_gt
  intro n
  have pos := (h.likesA r f).le.trans n.le
  have bx := apart r.b r.x0
  have cy := apart r.c r.y0
  exact h.pairs r.swapA.swapB (shift f.s).back
    ⟨take2 bx (h.noTall r.swapX f),take2 bx (f.ti _),take2 bx (f.ti _)⟩
    ⟨take2 cy ((f.ctr.bq _ r.x0 _).trans pos),take2 cy n.le,take2 cy ((h.lo _ _ r.z0).trans pos)⟩
    ⟨single _ (f.ctr.bq _ r.x0 _),single _ (f.ctr.cq _ r.y0 _),single _ (h.lo _ _ r.z0)⟩
    ⟨single _ (f.ctr.bq _ r.x0 _),single _ (f.ctr.cq _ r.y0 _),single _ (f.pj _)⟩

lemma highAt (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (b : Likes v {B} l) (w : v i {x} ≤ v i {z}) : v j {C} < v j {A,x} := by
  apply lt_of_not_ge
  intro n
  have p := (h.likesA r f).le
  have ax := apart r.a r.x0
  have cy := apart r.c r.y0
  have s := f.s
  have t : Four k j l i := ⟨⟨s.jk.symm,s.kl,s.jl⟩,s.ik.symm,s.ij.symm,s.il.symm⟩
  exact h.pairs r.swapB t
    ⟨take2 ax ((f.ctr.cq _ r.y0 _).trans p),take2 ax (h.topA r.swapB f.rev),
      take2 ax ((h.lo _ _ r.z0).trans p)⟩
    ⟨take2 cy n,take2 cy (f.tj _),take2 cy (f.tj _)⟩
    ⟨h.soft r.a r.x0 b.le,h.soft r.c r.y0 b.le,drop1 _ b.le⟩
    ⟨drop2 ax w,single _ (f.ctr.cq _ r.y0 _),single _ (f.pi _)⟩

lemma high (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (w : v i {x} ≤ v i {z}) : v j {C} ≤ v j {A,x} := by
  rcases h.likesB r f with b|b
  · exact (h.highAt r f.turn b w).le
  exact (h.highAt r f b w).le

lemma smallAt (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (c : Likes v {C} l) (w : v j {y} ≤ v j {z}) : v i {B,x} < v i {y} := by
  apply lt_of_not_ge
  intro n
  have p := (h.likesA r f).le
  have bx := apart r.b r.x0
  have ay := apart r.a r.y0
  exact h.pairs r.swapA (shift f.s).back
    ⟨drop2 ay n,take2 bx (f.ti _),take2 bx (f.ti _)⟩
    ⟨take2 ay ((f.ctr.bq _ r.x0 _).trans p),take2 ay (h.topA r f),
      take2 ay ((h.lo _ _ r.z0).trans p)⟩
    ⟨h.soft r.b r.x0 c.le,h.soft r.a r.y0 c.le,drop1 _ c.le⟩
    ⟨single _ (f.ctr.bq _ r.x0 _),drop2 ay w,single _ (f.pj _)⟩

lemma small (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (c : Likes v {C} l) (w : v i {y} ≤ v i {z}) : v i {B,x} ≤ v i {z} := by
  rcases le_total (v j {y}) (v j {z}) with p|p
  · exact (h.smallAt r f c p).le.trans w
  exact (h.smallAt r.swapY f c p).le

lemma triangle (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (c : Likes v {C} l) (hi : v i {B,x} ≤ v i {z})
    (hk : v k {B,x} ≤ v k {y}) (nk : v k {C} ≤ v k ∅)
    (hj : v j {C} ≤ v j {A,x}) : False := by
  have bx := apart r.b r.x0
  have ax := apart r.a r.x0
  have s := f.s
  have t : Four j l k i := ⟨⟨s.jl,s.jk,s.kl.symm⟩,s.ij.symm,s.il.symm,s.ik.symm⟩
  exact h.play t r.swapX.one
    ⟨mid3 r.ab bx hj,mid3 r.ab bx ((f.tj _).trans hj),mid3 r.ab bx ((f.tj _).trans hj)⟩
    ⟨drop3 r.ab ax ((f.ctr.bq _ r.x0 _).trans c.le),drop1 _ c.le,drop1 _ c.le⟩
    ⟨drop3 r.ab ax hk,single _ nk,single _ (h.lo _ _ r.z0)⟩
    ⟨drop3 r.ab ax hi,single _ (f.pi _),single _ (f.pi _)⟩

lemma force (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (c : Likes v {C} l) (nk : v k {C} ≤ v k ∅) (bc : v k {C} ≤ v k {B})
    (wx : v i {x} ≤ v i {z}) (wy : v i {y} ≤ v i {z}) : False := by
  have ha := h.high r f wx
  have hb := h.high r.swapX f wy
  have bx := apart r.b r.x0
  have ay := apart r.a r.y0
  have jg : Good (v j) {A,y} {B,x} {C} {z} :=
    ⟨drop2 bx ((f.tj _).trans hb),.inl hb,.inl ((f.tj _).trans hb)⟩
  have lg : Good (v l) {C} {B,x} {A,y} {z} :=
    ⟨h.soft r.b r.x0 c.le,h.soft r.a r.y0 c.le,drop1 _ c.le⟩
  rcases le_total (v k {B,x}) (v k {y}) with e|e
  · exact h.triangle r f c (h.small r f c wy) e nk ha
  have s := f.s
  have t : Four k j l i := ⟨⟨s.jk.symm,s.kl,s.jl⟩,s.ik.symm,s.ij.symm,s.il.symm⟩
  have g : v k {B,x} ≤ v k {z} := by
    apply le_of_not_gt
    intro u
    exact h.pairs r.swapA t
      ⟨drop2 ay e,take2 bx bc,.inl u.le⟩ jg lg
      ⟨single _ (f.ctr.bq _ r.x0 _),drop2 ay wy,single _ (f.pi _)⟩
  have p : v i {B,x} ≤ v i {y} := by
    apply le_of_not_gt
    intro u
    exact h.pairs r.swapA f.s.back
      ⟨drop2 ay u.le,take2 bx (f.ti _),take2 bx (f.ti _)⟩ jg lg
      ⟨single _ (f.ctr.bq _ r.x0 _),drop2 ay (e.trans g),single _ nk⟩
  exact h.triangle r.swapY f c p g nk ha

lemma preferred (r : Row H A B C x y z) (f : Backers v H A B C i j k l)
    (bc : v k {C} ≤ v k {B}) : Likes v {C} k := by
  apply lt_of_not_ge
  intro n
  have c := (h.likesB r.swapB f.rev).resolve_left (not_lt_of_ge n)
  rcases le_total (v i {x}) (v i {y}) with a|a
  · rcases le_total (v i {y}) (v i {z}) with b|b
    · exact h.force r f c n bc (a.trans b) b
    exact h.force r.swapY f c n bc a b
  rcases le_total (v i {x}) (v i {z}) with b|b
  · exact h.force r f c n bc b (a.trans b)
  exact h.force r.swapZ f c n bc b a

lemma full (r : Row H A B C x y z) (f : Backers v H A B C i j k l) :
    Likes v {C} k := by
  rcases le_total (v k {C}) (v k {B}) with b|b
  · exact h.preferred r f b
  exact (h.preferred r.swapB f.rev b).trans_le b

lemma double (r : Row H A B C x y z) (f : Backers v H A B C i j k l) :
    Many (Likes v {C}) := by
  intro d
  by_cases e : k = d
  · subst d
    exact ⟨l,f.s.kl.symm,h.full r f.turn⟩
  exact ⟨k,e,h.full r f⟩

lemma popAt (r : Row H A B C x y z) (c : Center v H A B C)
    (cm : Many (Likes v {C})) : Many (Likes v {A,x}) := by
  intro d
  obtain ⟨i,hi⟩ := c.hot x r.x0
  by_cases e : i = d
  · subst d
    by_contra w
    have p (j) (e : j ≠ i) : v j {A,x} ≤ v j ∅ :=
      le_of_not_gt fun g => w ⟨j,e,g⟩
    obtain ⟨j,ji,hj⟩ := cm i
    exact h.sole r.swapB.swapY hi p ji hj
  exact ⟨i,e,hi⟩

lemma pop (r : Row H A B C x y z) (c : Center v H A B C) (cm : Many (Likes v {C})) :
    ∀ g, g ∉ H → Many (Likes v {A,g}) := by
  intro g n
  rcases missing r n with e|e|e <;> subst g
  · exact h.popAt r c cm
  · exact h.popAt r.swapX c cm
  exact h.popAt r.swapZ c cm

lemma noneOff (a : A ∈ H) (e : ¬∃ i, Off v i ∧ E i A) : Many (Likes v {A}) := by
  intro i
  obtain ⟨j,ne,f⟩ := h.several a i
  exact ⟨j,ne,h.whenOn (fun u => e ⟨j,u,f⟩) f⟩

lemma withB (r : Row H A B C x y z) (c : Center v H A B C)
    (e : ∃ i, Off v i ∧ E i B) : False := by
  obtain ⟨i,pi,ei⟩ := e
  obtain ⟨ti,ui⟩ := h.whenOff pi ei
  have cm : Many (Likes v {C}) := by
    by_cases g : ∃ j, Off v j ∧ E j C
    · obtain ⟨j,pj,ej⟩ := g
      have ij : i ≠ j := by
        rintro rfl
        exact r.bc (ui _ ej).symm
      obtain ⟨k,l,t⟩ := moreFour ij
      exact h.double r ⟨c,t,pi,pj,ti,(h.whenOff pj ej).1⟩
    exact h.noneOff r.c g
  exact EfInactive.mark r h.lo h.no (h.pop r c cm) c.bq c.cq cm (h.supporter r.swapA)
    (.inl ⟨i,pi,ti⟩)

lemma finish (r : Row H A B C x y z) (c : Center v H A B C) : False := by
  by_cases b : ∃ i, Off v i ∧ E i B
  · exact h.withB r c b
  by_cases d : ∃ i, Off v i ∧ E i C
  · exact h.withB r.swapB c.rev d
  have cm := h.noneOff r.c d
  apply EfInactive.mark r h.lo h.no (h.pop r c cm) c.bq c.cq cm (h.supporter r.swapA)
  refine .inr ⟨h.noneOff r.b b,?_⟩
  intro i j
  obtain ⟨k,ki,kj,g⟩ := h.unionE r.b r.c r.bc i j
  refine ⟨k,ki,kj,?_⟩
  rcases g with p|p
  · exact .inl (h.whenOn (fun a => b ⟨k,a,p⟩) p)
  exact .inr (h.whenOn (fun a => d ⟨k,a,p⟩) p)

end State
end EfRest

open Finset Ef1SmallPairs EfEnd EfRest in
theorem ef1_four_inactive (v : Fin 4 → Finset (Fin 6) → ℝ) (H : Finset (Fin 6))
    (E : Fin 4 → Fin 6 → Prop) (hH : H.card = 3)
    (good : ∀ i g, E i g → v i ∅ < v i {g} ∨
      ((∀ x, v i {x} ≤ v i ∅) ∧ (∀ x, v i {x} ≤ v i {g}) ∧ (∀ x, E i x → x = g)))
    (pos : ∀ i g, v i ∅ < v i {g} → E i g)
    (lo : ∀ i g, g ∉ H → v i {g} ≤ v i ∅)
    (mat : ∀ i, ∃ f : Fin 6 → Fin 4, Set.InjOn f H ∧ ∀ g ∈ H, f g ≠ i ∧ E (f g) g)
    (off : ∃ i, ∀ x, v i {x} ≤ v i ∅) : Solution v := by
  by_contra hn
  have h : EfRest.State v H E := ⟨⟨lo,hn⟩,good,mat,off⟩
  obtain ⟨A,B,C,ab,ac,bc,e⟩ := card_eq_three.mp hH
  have l : (univ \ H).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _),hH]
    simp
  obtain ⟨x,y,z,xy,xz,yz,w⟩ := card_eq_three.mp l
  have r : Row H A B C x y z :=
    ⟨by rw [e]; simp,by rw [e]; simp,by rw [e]; simp,
      (mem_sdiff.mp (show x ∈ univ \ H by rw [w]; simp)).2,
      (mem_sdiff.mp (show y ∈ univ \ H by rw [w]; simp)).2,
      (mem_sdiff.mp (show z ∈ univ \ H by rw [w]; simp)).2,
      ab,ac,bc,xy,xz,yz⟩
  obtain ⟨_,_,_,_,_,s,c⟩ := h.star r
  exact h.finish s c

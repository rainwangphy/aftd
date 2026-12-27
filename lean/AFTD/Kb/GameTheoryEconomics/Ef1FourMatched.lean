import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraCommonPeak
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraRunner
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraObstruction

/-!
# ef1_four_matched

Topic: fair_division   Node: 1d66319619ec

Provenance: original. Related work: For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

Four agents with arbitrary real set values and six items admit a complete EF1 allocation with one deletion total per comparison if there exist four distinct singleton marks assigned one per agent, each at least as valuable as empty to its owner or tied for best among all singletons.
-/

namespace EfArm
open Finset Ef1SmallPairs EfMarks
local notation "I" => Fin 4
local notation "G" => Fin (4+2)
variable {v : Val 4} {q : Marks 4} {d e : Fin (4+2)}
variable {i j k l a b c f : Fin 4}
structure Seat (i j k l : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

lemma Seat.all (s : Seat i j k l) (x : I) : x = i ∨ x = j ∨ x = k ∨ x = l := by
  have he : ({i,j,k,l} : Finset I) = univ := by
    apply eq_univ_of_card
    simp [s.ij,s.ik,s.il,s.jk,s.jl,s.kl]
  simpa only [mem_insert,mem_singleton] using (show x ∈ ({i,j,k,l} : Finset I) from he.symm ▸ mem_univ _)

lemma Seat.last (s : Seat i j k l) (x : I) (hi : x ≠ i) (hj : x ≠ j) : x = k ∨ x = l :=
  ((s.all x).resolve_left hi).resolve_left hj

lemma Seat.reorder (s : Seat i j k l) (t : Seat a b c f) (hq : Function.Injective q) :
    ∃ p : Marks 4, Function.Injective p ∧ p i = q a ∧ p j = q b ∧ p k = q c ∧ p l = q f ∧
      ∀ x, ∃ y, p x = q y := by
  let p (x : I) := if x = i then q a else if x = j then q b else if x = k then q c else q f
  have hi : p i = q a := by simp [p]
  have hj : p j = q b := by simp [p,s.ij.symm]
  have hk : p k = q c := by simp [p,s.ik.symm,s.jk.symm]
  have hl : p l = q f := by simp [p,s.il.symm,s.jl.symm,s.kl.symm]
  refine ⟨p,?_,hi,hj,hk,hl,?_⟩
  · intro x y
    rcases s.all x with rfl|rfl|rfl|rfl <;> rcases s.all y with rfl|rfl|rfl|rfl <;>
      simp only [hi,hj,hk,hl,hq.eq_iff] <;> grind [Seat]
  intro x
  rcases s.all x with rfl|rfl|rfl|rfl
  · exact ⟨_,hi⟩
  · exact ⟨_,hj⟩
  · exact ⟨_,hk⟩
  · exact ⟨_,hl⟩

def Pair (u : Finset G → ℝ) (w x y z d e : G) :=
  Pass u {w,d} {x,e} ∧ Pass u {w,d} {y} ∧ Pass u {w,d} {z}

def One (u : Finset G → ℝ) (y w x z d e : G) :=
  Pass u {y} {w,d} ∧ Pass u {y} {x,e} ∧ Pass u {y} {z}

lemma play (ho : ¬ Solution v) (r : Board q d e)
    (s : Seat i j k l) (t : Seat a b c f)
    (hi : Pair (v i) (q a) (q b) (q c) (q f) d e)
    (hj : Pair (v j) (q b) (q a) (q c) (q f) e d)
    (hk : One (v k) (q c) (q a) (q b) (q f) d e)
    (hl : One (v l) (q f) (q a) (q b) (q c) d e) : False := by
  obtain ⟨p,hp,ha,hb,hc,hf,hq⟩ := s.reorder t r.inj
  have u : Board p d e := by
    refine ⟨hp,fun x => ?_,fun x => ?_,r.ne⟩
    · obtain ⟨y,h⟩ := hq x; rw [h]; exact r.left _
    obtain ⟨y,h⟩ := hq x; rw [h]; exact r.right _
  rw [← ha,← hb,← hc,← hf] at hi hj hk hl
  apply ho
  apply two u s.ij
  · refine ⟨hi.1,fun x xi xj => ?_⟩
    rcases s.last x xi xj with rfl|rfl
    · exact hi.2.1
    exact hi.2.2
  · refine ⟨hj.1,fun x xj xi => ?_⟩
    rcases s.last x xi xj with rfl|rfl
    · exact hj.2.1
    exact hj.2.2
  intro x xi xj
  rcases s.last x xi xj with rfl|rfl
  · refine ⟨hk.1,hk.2.1,fun y yi yj => ?_⟩
    rcases s.last y yi yj with rfl|rfl
    · exact .inl le_rfl
    exact hk.2.2
  refine ⟨hl.1,hl.2.1,fun y yi yj => ?_⟩
  rcases s.last y yi yj with rfl|rfl
  · exact hl.2.2
  exact .inl le_rfl

structure Bad (v : Val 4) (q : Marks 4) (d e : G) : Prop extends Start v q d e where
  pos : ∀ i, Safe v q i
  no : ¬ Solution v

lemma Bad.flip (r : Bad v q d e) : Bad v q e d := ⟨r.toStart.flip,r.pos,r.no⟩

lemma Bad.pair (r : Bad v q d e) {x y z w : G} (hx : x ≠ e)
    (h : v i {q i} ≤ v i {w,d}) : Pair (v i) w x y z d e :=
  ⟨dropLeft hx ((r.se _).trans h),(r.pos i).pass h _,(r.pos i).pass h _⟩

lemma Bad.one (r : Bad v q d e) {x y z w : G} (hw : w ≠ d) (hx : x ≠ e)
    (h : v i {q i} ≤ v i {y}) : One (v i) y w x z d e :=
  ⟨dropLeft hw ((r.sd _).trans h),dropLeft hx ((r.se _).trans h),(r.pos i).pass h _⟩

lemma Bad.own (r : Bad v q d e) : One (v i) (q i) (q a) (q b) (q c) d e :=
  r.one (r.left _) (r.right _) le_rfl

lemma hold {u : Finset G → ℝ} {w x y z : G} (hw : w ≠ d)
    (hx : u {x,e} ≤ u {w}) (hy : u {y} ≤ u {w}) (hz : u {z} ≤ u {w}) :
    Pair u w x y z d e :=
  ⟨ownPair hw hx,ownPair hw hy,ownPair hw hz⟩

structure Arrow (v : Val 4) (q : Marks 4) (d e : G) (i j : I) : Prop where
  ne : i ≠ j
  left : v i {q i} ≤ v i {q j,d}
  right : v i {q i} ≤ v i {q j,e}

lemma Arrow.flip (h : Arrow v q d e i j) : Arrow v q e d i j := ⟨h.ne,h.right,h.left⟩

lemma Bad.incoming (r : Bad v q d e) (j : I) : ∃ i, Arrow v q d e i j := by
  by_contra! h
  let X (a) := if a = j then ({q j,d,e} : Finset G) else {q a}
  apply r.no
  apply realize X
  · apply r.toBoard.full j j
    intro a g
    by_cases ha : a = j
    · subst a; simp [X]
    simp [X,ha]
  have xj : X j = {q j,d,e} := by simp [X]
  have xa (a) (ha : a ≠ j) : X a = {q a} := if_neg ha
  intro a l
  by_cases ha : a = j
  · subst a
    by_cases hl : l = j
    · subst l; exact .inl le_rfl
    rw [xj,xa _ hl]
    exact .inr (.inl ⟨q j,by simp,by simpa [r.left j,r.right j] using
      (tall r.toStart (by decide) r.no r.pos j l).le⟩)
  rw [xa _ ha]
  by_cases hl : l = j
  · rw [hl,xj]
    by_cases hu : v a {q a} ≤ v a {q j,d}
    · have he : v a {q j,e} ≤ v a {q a} := le_of_not_ge (fun hh => h a ⟨ha,hu,hh⟩)
      exact .inr (.inr ⟨d,by simp,by simpa [erase_insert_of_ne (r.left j),r.ne] using he⟩)
    exact .inr (.inr ⟨e,by simp,by simpa [erase_insert_of_ne (r.right j),erase_insert_of_ne r.ne] using le_of_not_ge hu⟩)
  rw [xa _ hl]
  exact (r.pos a).pass le_rfl _

lemma Bad.reverse (r : Bad v q d e) (h : Arrow v q d e i j) :
    v j {q i,d} < v j {q j} := by
  by_contra! hh
  let τ := Equiv.swap i j
  apply r.no
  apply two (r.toBoard.flip.perm τ) h.ne
  · unfold PairOK
    simp only [Function.comp_apply,τ,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact ⟨dropLeft (r.left _) ((r.sd _).trans h.right),fun _ _ _ =>
      (r.pos i).pass h.right _⟩
  · unfold PairOK
    simp only [Function.comp_apply,τ,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact ⟨dropLeft (r.right _) ((r.se _).trans hh),fun _ _ _ =>
      (r.pos j).pass hh _⟩
  intro a hai haj
  apply r.toStart.flip.keep
  rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne hai haj]

lemma Bad.skip (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k) :
    v k {q i} < v k ∅ ∨ v k {q i} < v k {d} ∨ v k {q i} < v k {e} := by
  by_contra! hu
  exact play r.no r.toBoard s (show Seat j k i l from (show Seat j k i l from ⟨s.jk,s.ij.symm,s.jl,s.ik.symm,s.kl,s.il⟩))
    (r.pair (r.right _) h.left) (r.flip.pair (r.left _) g.right)
    ⟨dropLeft (r.left _) hu.2.1,dropLeft (r.right _) hu.2.2,againstSingle hu.1⟩ r.own

lemma Bad.below (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k) : v k {q i} ≤ v k {q k} := by
  rcases r.skip s h g with u|u|u
  · exact (r.pos k).elim (fun h => u.le.trans h) (fun h => h _)
  · exact u.le.trans (r.sd _)
  exact u.le.trans (r.se _)

lemma Bad.smallOne (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k)
    (hd : v k {e} ≤ v k {d}) : Pass (v k) {d} {q i} := by
  rcases r.skip s h g with u|u|u
  · exact Ef1SmallPairs.single _ u.le
  · exact .inl u.le
  exact .inl (u.le.trans hd)

def Best (v : Val 4) (q : Marks 4) (d : G) (i a : I) :=
  v i {q i,d} ≤ v i {q a} ∧ ∀ z, z ≠ i → v i {q z} ≤ v i {q a}

def Strong (v : Val 4) (q : Marks 4) (i a : I) := v i {q i} ≤ v i {q a}

lemma Bad.turn (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k)
    (u : ¬ Strong v q k l) : Best v q d j k ∨ Best v q d j l := by
  obtain ⟨a,ha,hm⟩ := (univ.erase j).exists_max_image (fun z => v j {q z})
    ⟨i,mem_erase.mpr ⟨s.ij,mem_univ _⟩⟩
  have best (z : I) (hz : z ≠ j) := hm z (mem_erase.mpr ⟨hz,mem_univ _⟩)
  have hi := best i s.ij
  have hk := best k s.jk.symm
  have hl := best l s.jl.symm
  have hd : v j {q j,d} ≤ v j {q a} := by
    by_contra! he
    exact play r.no r.toBoard (show Seat j k i l from ⟨s.jk,s.ij.symm,s.jl,s.ik.symm,s.kl,s.il⟩) (show Seat j k i l from ⟨s.jk,s.ij.symm,s.jl,s.ik.symm,s.kl,s.il⟩)
      ⟨dropRight (r.right _) (hk.trans he.le),.inl (hi.trans he.le),.inl (hl.trans he.le)⟩
      (hold (r.right _) (r.reverse g).le (r.below s h g) (le_of_not_ge u))
      r.own r.own
  rcases s.all a with hai|haj|hak|hal
  · subst a
    exact (play r.no r.toBoard s (show Seat j i k l from ⟨s.ij.symm,s.jk,s.jl,s.ik,s.il,s.kl⟩) (r.pair (r.right _) h.left)
      (hold (r.right _) hd hk hl) r.own r.own).elim
  · exact ((mem_erase.mp ha).1 haj).elim
  · subst a; exact .inl ⟨hd,best⟩
  subst a; exact .inr ⟨hd,best⟩

lemma Bad.exclude (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e k i)
    (u : Best v q d j k) : False :=
  play r.no r.toBoard (show Seat i k j l from ⟨s.ik,s.ij,s.il,s.jk.symm,s.kl,s.jl⟩) (show Seat j i k l from ⟨s.ij.symm,s.jk,s.jl,s.ik,s.il,s.kl⟩) (r.pair (r.right _) h.left)
    (r.flip.pair (r.left _) g.right)
    ⟨.inl u.1,dropRight (r.right _) (u.2 _ s.ij),.inl (u.2 _ s.jl.symm)⟩ r.own

lemma Bad.corner (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k) (w : Arrow v q d e l i) :
    Best v q d j k ∨ Strong v q k l := by
  by_cases u : Strong v q k l
  · exact .inr u
  exact .inl ((r.turn s h g u).resolve_right (r.exclude (show Seat i j l k from ⟨s.ij,s.il,s.ik,s.jl,s.jk,s.kl.symm⟩) h w))

lemma Bad.half (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e k l)
    (u : Best v q d j k ∨ Strong v q j k)
    (w : Best v q e l i ∨ Strong v q l i) : False := by
  refine play r.no r.toBoard (show Seat i k j l from ⟨s.ik,s.ij,s.il,s.jk.symm,s.kl,s.jl⟩) (show Seat j l k i from ⟨s.jl,s.jk,s.ij.symm,s.kl.symm,s.il.symm,s.ik.symm⟩) (r.pair (r.right _) h.left)
    (r.flip.pair (r.left _) g.right) ?_ ?_
  · rcases u with u|u
    · exact ⟨.inl u.1,dropRight (r.right _) (u.2 _ s.jl.symm),.inl (u.2 _ s.ij)⟩
    exact r.one (r.left _) (r.right _) u
  rcases w with w|w
  · exact ⟨dropRight (r.left _) (w.2 _ s.jl),.inl w.1,.inl (w.2 _ s.kl)⟩
  exact r.one (r.left _) (r.right _) w

lemma Bad.square (r : Bad v q d e) (s : Seat i j k l)
    (h : Arrow v q d e i j) (g : Arrow v q d e j k)
    (w : Arrow v q d e k l) (z : Arrow v q d e l i) : False := by
  have hu := r.corner s h g z
  have hv := r.corner (show Seat j k l i from ⟨s.jk,s.jl,s.ij.symm,s.kl,s.ik.symm,s.il.symm⟩) g w h
  have hw := r.flip.corner (show Seat k l i j from ⟨s.kl,s.ik.symm,s.jk.symm,s.il.symm,s.jl.symm,s.ij⟩) w.flip z.flip g.flip
  have hz := r.flip.corner (show Seat l i j k from ⟨s.il.symm,s.jl.symm,s.kl.symm,s.ij,s.ik,s.jk⟩) z.flip h.flip w.flip
  have h₁ := r.half s h w
  have h₂ := r.half (show Seat j k l i from ⟨s.jk,s.jl,s.ij.symm,s.kl,s.ik.symm,s.il.symm⟩) g z
  tauto

structure Tri (v : Val 4) (q : Marks 4) (d e : G) (i j k l : I) : Prop where
  s : Seat i j k l
  h : Arrow v q d e i j
  g : Arrow v q d e j k
  w : Arrow v q d e k i

lemma Tri.rot (t : Tri v q d e i j k l) : Tri v q d e j k i l := by
  have s := t.s
  exact ⟨(show Seat j k i l from ⟨s.jk,s.ij.symm,s.jl,s.ik.symm,s.kl,s.il⟩),t.g,t.w,t.h⟩

lemma Tri.flip (t : Tri v q d e i j k l) : Tri v q e d i j k l :=
  ⟨t.s,t.h.flip,t.g.flip,t.w.flip⟩

lemma Bad.fork (r : Bad v q d e) (t : Tri v q d e i j k l) :
    Best v q d j l ∨ Strong v q k l := by
  by_cases u : Strong v q k l
  · exact .inr u
  exact .inl ((r.turn t.s t.h t.g u).resolve_left (r.exclude t.s t.h t.w))

lemma Bad.outPair (r : Bad v q d e) (t : Tri v q d e i j k l) :
    v l {q j,d} ≤ v l {q l} := by
  have s := t.s
  by_contra! hu
  rcases r.fork t with g|h
  · exact play r.no r.toBoard (show Seat l j i k from ⟨s.jl.symm,s.il.symm,s.kl.symm,s.ij.symm,s.jk,s.ik⟩) (show Seat j l i k from ⟨s.jl,s.ij.symm,s.jk,s.il.symm,s.kl.symm,s.ik⟩) (r.pair (r.right _) hu.le)
      (hold (r.right _) g.1 (g.2 _ s.ij) (g.2 _ s.jk.symm)) r.own r.own
  exact play r.no r.toBoard (show Seat l j k i from ⟨s.jl.symm,s.kl.symm,s.il.symm,s.jk,s.ij.symm,s.ik.symm⟩) (show Seat j k l i from ⟨s.jk,s.jl,s.ij.symm,s.kl,s.ik.symm,s.il.symm⟩) (r.pair (r.right _) hu.le)
    (r.flip.pair (r.left _) t.g.right) (r.one (r.left _) (r.right _) h) r.own

lemma Bad.outMark (r : Bad v q d e) (t : Tri v q d e i j k l) :
    v l {q i} ≤ v l {q l} := by
  have s := t.s
  by_contra! hu
  rcases r.fork t with g|h
  · exact play r.no r.toBoard (show Seat i j l k from ⟨s.ij,s.il,s.ik,s.jl,s.jk,s.kl.symm⟩) (show Seat j l i k from ⟨s.jl,s.ij.symm,s.jk,s.il.symm,s.kl.symm,s.ik⟩) (r.pair (r.right _) t.h.left)
      (hold (r.right _) g.1 (g.2 _ s.ij) (g.2 _ s.jk.symm))
      (r.one (r.left _) (r.right _) hu.le) r.own
  exact play r.no r.toBoard s (show Seat j k l i from ⟨s.jk,s.jl,s.ij.symm,s.kl,s.ik.symm,s.il.symm⟩) (r.pair (r.right _) t.h.left)
    (r.flip.pair (r.left _) t.g.right) (r.one (r.left _) (r.right _) h)
    (r.one (r.left _) (r.right _) hu.le)

lemma Bad.previous (r : Bad v q d e) (t : Tri v q d e i j k l) :
    v j {q i} ≤ v j {q j} := by
  have s := t.s
  by_contra! hu
  exact play r.no r.toBoard (show Seat i l j k from ⟨s.il,s.ij,s.ik,s.jl.symm,s.kl.symm,s.jk⟩) (show Seat j l i k from ⟨s.jl,s.ij.symm,s.jk,s.il.symm,s.kl.symm,s.ik⟩) (r.pair (r.right _) t.h.left)
    (hold (r.right _) (r.outPair t) (r.outMark t) (r.outMark t.rot.rot))
    (r.one (r.left _) (r.right _) hu.le) r.own

lemma Bad.force (r : Bad v q d e) (t : Tri v q d e i j k l) :
    v j {q j} ≤ v j {q l,e} := by
  have s := t.s
  by_contra! hu
  exact play r.no r.toBoard (show Seat j l i k from ⟨s.jl,s.ij.symm,s.jk,s.il.symm,s.kl.symm,s.ik⟩) (show Seat j l i k from ⟨s.jl,s.ij.symm,s.jk,s.il.symm,s.kl.symm,s.ik⟩)
    (hold (r.left _) hu.le (r.previous t) (r.below t.rot.rot.s t.w t.h))
    (hold (r.right _) (r.outPair t) (r.outMark t) (r.outMark t.rot.rot)) r.own r.own

lemma Bad.star (r : Bad v q d e) (t : Tri v q d e i j k l) : Arrow v q d e j l :=
  ⟨t.s.jl,r.flip.force t.flip,r.force t⟩

lemma Bad.lastBoard (r : Bad v q d e) (t : Tri v q d e i j k l)
    (w : Seat a k c j)
    (ha : Pair (v a) (q l) (q i) d (q j) (q k) e)
    (hc : One (v c) d (q l) (q i) (q j) (q k) e) : False := by
  have s := t.s
  let p : Marks 4 := fun z => if z = k then d else q z
  have hp : Board p (q k) e := changeMark r.toBoard k
  have hi : p i = q i := if_neg s.ik
  have hj : p j = q j := if_neg s.jk
  have hk : p k = d := if_pos rfl
  have hl : p l = q l := if_neg s.kl.symm
  apply play r.no hp w (show Seat l i k j from ⟨s.il.symm,s.kl.symm,s.jl.symm,s.ik,s.ij,s.jk.symm⟩) <;> rw [hi,hj,hk,hl]
  · exact ha
  · exact ⟨dropLeft (r.inj.ne s.kl.symm) t.w.right,
      (r.pos k).pass t.w.right _,(r.pos k).pass t.w.right _⟩
  · exact hc
  exact ⟨dropLeft (r.inj.ne s.kl.symm) (r.below t.rot.rot.s t.w t.h),
    dropLeft (r.right _) (r.se _),(r.pos j).pass le_rfl _⟩

lemma Bad.outLow (r : Bad v q d e) (t : Tri v q d e i j k l) :
    v l {q l,q k} ≤ v l {d} := by
  have s := t.s
  by_contra! hu
  let p : Marks 4 := fun z => if z = k then d else q z
  have hp : Board p (q k) e := changeMark r.toBoard k
  have hi : p i = q i := if_neg s.ik
  have hj : p j = q j := if_neg s.jk
  have hk : p k = d := if_pos rfl
  have hl : p l = q l := if_neg s.kl.symm
  have ht := tall r.toStart (by decide) r.no r.pos
  apply play r.no hp (show Seat l k i j from ⟨s.kl.symm,s.il.symm,s.jl.symm,s.ik.symm,s.jk.symm,s.ij⟩) (show Seat l k i j from ⟨s.kl.symm,s.il.symm,s.jl.symm,s.ik.symm,s.jk.symm,s.ij⟩) <;> rw [hi,hj,hk,hl]
  · exact ⟨dropRight r.ne hu.le,ownPair (r.inj.ne s.kl.symm) (r.outMark t),
      ownPair (r.inj.ne s.kl.symm) (r.outMark t.rot)⟩
  · exact ⟨dropLeft (r.inj.ne s.kl.symm) (ht k k).le,.inl (ht k i).le,.inl (ht k j).le⟩
  · exact ⟨dropLeft (r.inj.ne s.kl.symm) (r.previous t.rot.rot),
      dropLeft r.ne (r.se _),(r.pos i).pass le_rfl _⟩
  exact ⟨dropLeft (r.inj.ne s.kl.symm) (r.below t.rot.rot.s t.w t.h),
    dropLeft r.ne (r.se _),(r.pos j).pass le_rfl _⟩

lemma Bad.inHigh (r : Bad v q d e) (t : Tri v q d e i j k l)
    (hd : v i {e} ≤ v i {d}) :
    v i {d} ≤ v i {q l,q k} ∧ v i ∅ ≤ v i {q l,q k} := by
  have s := t.s
  have hn : ¬ Pass (v i) {d} {q l,q k} := by
    intro h
    apply r.lastBoard t (show Seat l k i j from ⟨s.kl.symm,s.il.symm,s.jl.symm,s.ik.symm,s.jk.symm,s.ij⟩) _ ⟨h,dropLeft (r.right _) hd,
      r.smallOne t.rot.s t.g t.w hd⟩
    exact hold (r.inj.ne s.kl.symm) (r.flip.reverse (r.flip.star t.rot.rot.flip)).le
      (r.sd _) (r.outMark t.rot)
  exact ⟨le_of_not_ge fun h => hn (.inl h),le_of_not_ge fun h => hn (Ef1SmallPairs.single _ h)⟩

lemma Bad.finish (r : Bad v q d e) (t : Tri v q d e i j k l)
    (hd : v l {e} ≤ v l {d}) (h : v i {e} ≤ v i {q l,q k}) (h' : v i ∅ ≤ v i {q l,q k}) :
    False := by
  have s := t.s
  exact r.lastBoard t (show Seat i k l j from ⟨s.ik,s.il,s.ij,s.kl,s.jk.symm,s.jl.symm⟩)
    ⟨dropLeft (r.right _) h,againstSingle h',againstSingle h'⟩
    ⟨.inl (r.outLow t),dropLeft (r.right _) hd,
      r.smallOne (show Seat j k l i from ⟨s.jk,s.jl,s.ij.symm,s.kl,s.ik.symm,s.il.symm⟩) t.g (r.star t.rot) hd⟩

lemma Bad.triangle (r : Bad v q d e) (t : Tri v q d e i j k l) : False := by
  have h : v i {d} ≤ v i {q l,q k} ∧ v i {e} ≤ v i {q l,q k} ∧ v i ∅ ≤ v i {q l,q k} := by
    rcases le_total (v i {e}) (v i {d}) with u|u
    · obtain ⟨ha,hb⟩ := r.inHigh t u
      exact ⟨ha,u.trans ha,hb⟩
    obtain ⟨ha,hb⟩ := r.flip.inHigh t.flip u
    exact ⟨u.trans ha,ha,hb⟩
  rcases le_total (v l {e}) (v l {d}) with u|u
  · exact r.finish t u h.2.1 h.2.2
  exact r.flip.finish t.flip u h.1 h.2.2

lemma Bad.separate (r : Bad v q d e) (h : Arrow v q d e i j) (g : Arrow v q d e j k) :
    i ≠ k := by
  rintro rfl
  exact (r.reverse h).not_ge g.left

lemma Bad.cycle (r : Bad v q d e) (h : Arrow v q d e i j) (g : Arrow v q d e j k)
    (w : Arrow v q d e k i) : False := by
  have hlt : ({i,j,k} : Finset I).card < (univ : Finset I).card := by
    simp [h.ne,g.ne,w.ne.symm]
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hl
  exact r.triangle ⟨⟨h.ne,w.ne.symm,Ne.symm hl.1,g.ne,Ne.symm hl.2.1,Ne.symm hl.2.2⟩,h,g,w⟩

lemma Bad.impossible (r : Bad v q d e) : False := by
  let l : I := 0
  obtain ⟨k,w⟩ := r.incoming l
  obtain ⟨j,g⟩ := r.incoming k
  obtain ⟨i,h⟩ := r.incoming j
  by_cases hil : i = l
  · rw [← hil] at w; exact r.cycle h g w
  have s : Seat i j k l := ⟨h.ne,r.separate h g,hil,g.ne,r.separate g w,w.ne⟩
  obtain ⟨a,z⟩ := r.incoming i
  rcases s.all a with ha|ha|ha|ha <;> rw [ha] at z
  · exact z.ne rfl
  · exact r.separate z h rfl
  · exact r.cycle h g z
  exact r.square s h g w z

end EfArm

open EfMarks Ef1SmallPairs in
theorem ef1_four_matched (v : Fin 4 → Finset (Fin (4+2)) → ℝ)
    (q : Fin 4 → Fin (4+2)) (hq : Function.Injective q)
    (hpos : ∀ i, v i ∅ ≤ v i {q i} ∨ ∀ x, v i {x} ≤ v i {q i}) :
    ∃ a : Fin (4+2) → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin (4+2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  change Solution v
  by_contra ho
  obtain ⟨p,hp,hm,he⟩ := improve v q hq
  obtain ⟨d,e,b⟩ := leftovers hp
  have hv (i) : Safe v p i := Safe.improve (q:=q) (hpos i) (hm i)
  have s : Start v p d e := ⟨b,he,fresh hp he d b.left,fresh hp he e b.right,
    fun a => (hv a).sign⟩
  exact EfArm.Bad.impossible ⟨s,hv,ho⟩

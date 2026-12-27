import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_four_star_endgame

Topic: fair_division   Node: 50b4b387beae

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

Four agents value six items. Three items are marks. Each other singleton or pair consisting only of unmarked items is at most empty for everyone. After omitting any one agent, the three marks can be assigned one per remaining agent with each assigned singleton strictly above empty for its owner. Then a complete EF1 allocation exists with at most one deletion total per comparison.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

namespace EfEnd
open Finset Ef1SmallPairs

abbrev G := Fin (4+2)
abbrev I := Fin 4
abbrev Bag := Finset G
abbrev Values := I → Bag → ℝ

structure Base (v : Values) (H : Bag) : Prop where
  lo : ∀ i x, x ∉ H → v i {x} ≤ v i ∅
  mat : ∀ i, ∃ f : G → I, Set.InjOn f H ∧ ∀ x ∈ H, f x ≠ i ∧ v (f x) ∅ < v (f x) {x}
  no : ¬ Solution v
structure Block (v : Values) (H : Bag) : Prop extends Base v H where
  lp : ∀ i x y, x ∉ H → y ∉ H → v i {x,y} ≤ v i ∅

structure Row (H : Bag) (A B C x y z : G) : Prop where
  a : A ∈ H
  b : B ∈ H
  c : C ∈ H
  x0 : x ∉ H
  y0 : y ∉ H
  z0 : z ∉ H
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {v : Values} {H X Y Z W : Bag} {A B C x y z : G} {i j k l : I}
variable {u : Bag → ℝ}

lemma apart (ha : A ∈ H) (hx : x ∉ H) : A ≠ x := fun e => hx (e ▸ ha)

namespace Row
variable (r : Row H A B C x y z)
include r

lemma swapA : Row H B A C x y z :=
  ⟨r.b,r.a,r.c,r.x0,r.y0,r.z0,r.ab.symm,r.bc,r.ac,r.xy,r.xz,r.yz⟩
lemma swapB : Row H A C B x y z :=
  ⟨r.a,r.c,r.b,r.x0,r.y0,r.z0,r.ac,r.ab,r.bc.symm,r.xy,r.xz,r.yz⟩
lemma swapX : Row H A B C y x z :=
  ⟨r.a,r.b,r.c,r.y0,r.x0,r.z0,r.ab,r.ac,r.bc,r.xy.symm,r.yz,r.xz⟩
lemma swapY : Row H A B C x z y :=
  ⟨r.a,r.b,r.c,r.x0,r.z0,r.y0,r.ab,r.ac,r.bc,r.xz,r.xy,r.yz.symm⟩
lemma swapZ : Row H A B C z y x :=
  ⟨r.a,r.b,r.c,r.z0,r.y0,r.x0,r.ab,r.ac,r.bc,r.yz.symm,r.xz.symm,r.xy.symm⟩

lemma all (g : G) : g = A ∨ g = B ∨ g = C ∨ g = x ∨ g = y ∨ g = z := by
  have h : ({A,B,C,x,y,z} : Bag) = univ := by
    apply eq_univ_of_card
    simp [r.ab,r.ac,r.bc,r.xy,r.xz,r.yz,apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,G]
  have hg : g ∈ ({A,B,C,x,y,z} : Bag) := h.symm ▸ mem_univ g
  simpa only [mem_insert,mem_singleton] using hg

end Row

structure Trio (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

lemma Trio.flip (t : Trio i j k) : Trio j i k := ⟨t.ij.symm,t.jk,t.ik⟩
lemma Trio.rev (t : Trio i j k) : Trio k j i := ⟨t.jk.symm,t.ik.symm,t.ij.symm⟩
lemma Trio.rot (t : Trio i j k) : Trio j k i := ⟨t.jk,t.ij.symm,t.ik.symm⟩
lemma Trio.back (t : Trio i j k) : Trio i k j := ⟨t.ik,t.ij,t.jk.symm⟩

structure Four (i j k l : I) : Prop extends Trio i j k where
  il : i ≠ l
  jl : j ≠ l
  kl : k ≠ l

lemma Four.all (t : Four i j k l) (a : I) : a = i ∨ a = j ∨ a = k ∨ a = l := by
  have h : ({i,j,k,l} : Finset I) = univ := by
    apply eq_univ_of_card
    simp [t.ij,t.ik,t.il,t.jk,t.jl,t.kl,I]
  simpa only [mem_insert,mem_singleton] using
    (show a ∈ ({i,j,k,l} : Finset I) from h.symm ▸ mem_univ a)

lemma Trio.more (t : Trio i j k) : ∃ l, Four i j k l := by
  obtain ⟨l,h⟩ := (show ∀ i j k : Fin 4, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l by decide +kernel) i j k
  exact ⟨l,t,h.1,h.2.1,h.2.2⟩

def Pack (X Y Z W : Bag) := ∀ g,
  (g ∈ X ∧ g ∉ Y ∧ g ∉ Z ∧ g ∉ W) ∨ (g ∈ Y ∧ g ∉ X ∧ g ∉ Z ∧ g ∉ W) ∨
  (g ∈ Z ∧ g ∉ X ∧ g ∉ Y ∧ g ∉ W) ∨ (g ∈ W ∧ g ∉ X ∧ g ∉ Y ∧ g ∉ Z)

def Good (u : Bag → ℝ) (X Y Z W : Bag) :=
  Pass u X Y ∧ Pass u X Z ∧ Pass u X W

lemma Base.play (h : Base v H) (t : Four i j k l) (p : Pack X Y Z W)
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

lemma Base.play3 (h : Base v H) (t : Trio i j k) (p : Pack X Y Z ∅)
    (hi : Good (v i) X Y Z ∅) (hj : Good (v j) Y X Z ∅)
    (hk : Good (v k) Z X Y ∅) (hl : ∀ l, Good (v l) ∅ X Y Z) : False := by
  obtain ⟨l,tl⟩ := t.more
  exact h.play tl p hi hj hk (hl l)

lemma take2 (e : A ≠ x) (h : u Y ≤ u {A}) : Pass u {A,x} Y :=
  .inr (.inl ⟨x,by simp,by simpa [erase_insert_of_ne e] using h⟩)

lemma drop2 (e : A ≠ x) (h : u {x} ≤ u Y) : Pass u Y {A,x} :=
  .inr (.inr ⟨A,by simp,by simpa [e] using h⟩)

lemma take3 (e : A ≠ z) (d : x ≠ z) (h : u Y ≤ u {A,x}) : Pass u {A,x,z} Y :=
  .inr (.inl ⟨z,by simp,by simpa [erase_insert_of_ne e,erase_insert_of_ne d] using h⟩)

lemma mid3 (e : A ≠ B) (d : B ≠ y) (h : u Y ≤ u {A,y}) : Pass u {A,B,y} Y :=
  .inr (.inl ⟨B,by simp,by simpa [erase_insert_of_ne e,d] using h⟩)

lemma drop3 (e : A ≠ x) (d : A ≠ z) (h : u {x,z} ≤ u Y) : Pass u Y {A,x,z} :=
  .inr (.inr ⟨A,by simp,by simpa [e,d] using h⟩)

lemma dropMid (e : A ≠ x) (d : x ≠ z) (h : u {A,z} ≤ u Y) : Pass u Y {A,x,z} :=
  .inr (.inr ⟨x,by simp,by simpa [erase_insert_of_ne e,d] using h⟩)

lemma drop1 (x : G) (h : u ∅ ≤ u Y) : Pass u Y {x} :=
  .inr (.inr ⟨x,by simp,by simpa using h⟩)

namespace Row
variable (r : Row H A B C x y z)
include r

lemma pairs : Pack {A,x} {B,y} {C,z} ∅ := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

lemma left : Pack {A,x,z} {B,y} {C} ∅ := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

lemma right : Pack {A,B,y} {x} {C,z} ∅ := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

lemma one : Pack {A,B,y} {C} {x} {z} := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

lemma two : Pack {A,x} {C} {B,y} {z} := by
  intro g
  rcases r.all g with e|e|e|e|e|e <;> subst g <;>
    simp [r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      r.xy,r.xy.symm,r.xz,r.xz.symm,r.yz,r.yz.symm,
      apart r.a r.x0,apart r.a r.y0,apart r.a r.z0,
      apart r.b r.x0,apart r.b r.y0,apart r.b r.z0,
      apart r.c r.x0,apart r.c r.y0,apart r.c r.z0,
      (apart r.a r.x0).symm,(apart r.a r.y0).symm,(apart r.a r.z0).symm,
      (apart r.b r.x0).symm,(apart r.b r.y0).symm,(apart r.b r.z0).symm,
      (apart r.c r.x0).symm,(apart r.c r.y0).symm,(apart r.c r.z0).symm]

end Row

abbrev Likes (v : Values) (b : Bag) (i : I) := v i ∅ < v i b
def Many (P : I → Prop) := ∀ i, ∃ j, j ≠ i ∧ P j
def Match (P Q : I → Prop) := ∃ i j, i ≠ j ∧ P i ∧ Q j

lemma Base.many (h : Base v H) (ha : A ∈ H) : Many (Likes v {A}) := by
  intro i
  obtain ⟨f,_,hf⟩ := h.mat i
  exact ⟨_,hf A ha⟩

lemma Base.two (h : Base v H) (ha : A ∈ H) (hb : B ∈ H) (e : A ≠ B) (i : I) :
    ∃ j k, Trio i j k ∧ Likes v {A} j ∧ Likes v {B} k := by
  obtain ⟨f,inj,hf⟩ := h.mat i
  exact ⟨f A,f B,⟨(hf A ha).1.symm,(hf B hb).1.symm,fun q => e (inj ha hb q)⟩,
    (hf A ha).2,(hf B hb).2⟩

lemma Base.union (h : Base v H) (ha : A ∈ H) (hb : B ∈ H) (e : A ≠ B) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (Likes v {A} k ∨ Likes v {B} k) := by
  obtain ⟨a,b,t,qa,qb⟩ := h.two ha hb e i
  by_cases d : a = j
  · exact ⟨b,t.ik.symm,d ▸ t.jk.symm,.inr qb⟩
  exact ⟨a,t.ij.symm,d,.inl qa⟩

def Lead (v : Values) (X Y Z : Bag) (i : I) :=
  Likes v X i ∧ v i Y ≤ v i X ∧ v i Z ≤ v i X

def Winner (v : Values) (X Y Z : Bag) :=
  ∃ i j k, Trio i j k ∧ Lead v X Y Z i ∧ Likes v Y j ∧ Likes v Z k

lemma winner (t : Trio i j k) (hi : Likes v X i) (hj : Likes v Y j) (hk : Likes v Z k) :
    Winner v X Y Z ∨ Winner v Y X Z ∨ Winner v Z X Y := by
  classical
  let U : Finset (I × I × I) := univ.filter (fun p => Trio p.1 p.2.1 p.2.2 ∧
    Likes v X p.1 ∧ Likes v Y p.2.1 ∧ Likes v Z p.2.2)
  let f (p : I × I × I) := v p.1 X + v p.2.1 Y + v p.2.2 Z
  have ne : U.Nonempty := ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,t,hi,hj,hk⟩⟩
  obtain ⟨⟨a,b,c⟩,hu,hm⟩ := exists_max_image U f ne
  have hv : Trio a b c ∧ Likes v X a ∧ Likes v Y b ∧ Likes v Z c :=
    (mem_filter.mp hu).2
  obtain ⟨s,ha,hb,hc⟩ := hv
  have le (d e g : I) (w : Trio d e g) (hd : Likes v X d) (he : Likes v Y e)
      (hg : Likes v Z g) :
      v d X + v e Y + v g Z ≤ v a X + v b Y + v c Z :=
    hm (d,e,g) (mem_filter.mpr ⟨mem_univ _,w,hd,he,hg⟩)
  by_cases p : v a Y ≤ v a X ∧ v a Z ≤ v a X
  · exact .inl ⟨a,b,c,s,⟨ha,p⟩,hb,hc⟩
  by_cases q : v b X ≤ v b Y ∧ v b Z ≤ v b Y
  · exact .inr (.inl ⟨b,a,c,s.flip,⟨hb,q⟩,ha,hc⟩)
  by_cases o : v c X ≤ v c Z ∧ v c Y ≤ v c Z
  · exact .inr (.inr ⟨c,a,b,s.rot.rot,⟨hc,o⟩,ha,hb⟩)
  exfalso
  have any {p q r : ℝ} (h : ¬(q ≤ p ∧ r ≤ p)) : p < q ∨ p < r :=
    (lt_or_ge p q).imp_right fun e => lt_of_not_ge fun g => h ⟨e,g⟩
  rcases any p with p|p
  · rcases any q with q|q
    · have h := le b a c s.flip (hb.trans q) (ha.trans p) hc
      linarith only [h,p,q]
    rcases any o with o|o
    · have h := le c a b s.rot.rot (hc.trans o) (ha.trans p) (hb.trans q)
      linarith only [h,p,q,o]
    have h := le a c b s.back ha (hc.trans o) (hb.trans q)
    linarith only [h,q,o]
  rcases any o with o|o
  · have h := le c b a s.rev (hc.trans o) hb (ha.trans p)
    linarith only [h,p,o]
  rcases any q with q|q
  · have h := le b c a s.rot (hb.trans q) (hc.trans o) (ha.trans p)
    linarith only [h,p,q,o]
  have h := le a c b s.back ha (hc.trans o) (hb.trans q)
  linarith only [h,q,o]

lemma Base.soft (h : Base v H) (a : A ∈ H) (d : x ∉ H) (p : v i ∅ ≤ v i X) :
    Pass (v i) X {A,x} :=
  drop2 (apart a d) ((h.lo i x d).trans p)

lemma Block.soft3 (h : Block v H) (a : A ∈ H) (d : x ∉ H) (e : z ∉ H)
    (p : v i ∅ ≤ v i X) : Pass (v i) X {A,x,z} :=
  drop3 (apart a d) (apart a e) ((h.lp i x z d e).trans p)

lemma Base.pos (h : Base v H) (b : B ∈ H) (c : C ∈ H) (f : y ∉ H) (g : z ∉ H)
    (p : v i ∅ ≤ v i X) : Good (v i) X {B,y} {C,z} ∅ :=
  ⟨h.soft b f p,h.soft c g p,.inl p⟩

lemma keep2 (e : A ≠ x) (p : Lead v {A} Y Z i) : Good (v i) {A,x} Y Z ∅ :=
  ⟨take2 e p.2.1,take2 e p.2.2,take2 e p.1.le⟩

lemma keep3 (e : A ≠ z) (f : x ≠ z) (p : Lead v {A,x} Y Z i) :
    Good (v i) {A,x,z} Y Z ∅ :=
  ⟨take3 e f p.2.1,take3 e f p.2.2,take3 e f p.1.le⟩

lemma Base.three (h : Base v H) (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Good (v i) {A,x} {B,y} {C,z} ∅) (hj : Good (v j) {B,y} {A,x} {C,z} ∅)
    (hk : Good (v k) {C,z} {A,x} {B,y} ∅) : False :=
  h.play3 t r.pairs hi hj hk (fun _ =>
    ⟨h.soft r.a r.x0 le_rfl,h.soft r.b r.y0 le_rfl,h.soft r.c r.z0 le_rfl⟩)

lemma Block.left (h : Block v H) (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Good (v i) {A,x,z} {B,y} {C} ∅) (hj : Good (v j) {B,y} {A,x,z} {C} ∅)
    (hk : Likes v {C} k) : False :=
  h.play3 t r.left hi hj
    ⟨h.soft3 r.a r.x0 r.z0 hk.le,h.soft r.b r.y0 hk.le,.inl hk.le⟩
    (fun _ => ⟨h.soft3 r.a r.x0 r.z0 le_rfl,h.soft r.b r.y0 le_rfl,drop1 C le_rfl⟩)

lemma Block.noWin (h : Block v H) (r : Row H A B C x y z) :
    ¬ Winner v {A,x} {B,y} {C} := by
  rintro ⟨i,j,k,t,hi,hj,hk⟩
  exact h.left r t (keep3 (apart r.a r.z0) r.xz hi)
    ⟨h.soft3 r.a r.x0 r.z0 hj.le,drop1 C hj.le,.inl hj.le⟩ hk

lemma Block.distinct (h : Block v H) (r : Row H A B C x y z) (t : Trio i j k)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) (hk : Likes v {C} k) : False := by
  rcases winner t hi hj hk with a|a|a
  · exact h.noWin r a
  · exact h.noWin r.swapA.swapX a
  obtain ⟨d,e,f,s,hd,he,hf⟩ := a
  exact h.three r s.rot (h.pos r.b r.c r.y0 r.z0 he.le)
    (h.pos r.a r.c r.x0 r.z0 hf.le) (keep2 (apart r.c r.z0) hd)

lemma Block.forced (h : Block v H) (r : Row H A B C x y z) (e : i ≠ j)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) : Likes v {C} i := by
  obtain ⟨a,ea,hc⟩ := h.many r.c j
  have ai : a = i := by
    by_contra u
    exact h.distinct r ⟨e,(Ne.symm u),(Ne.symm ea)⟩ hi hj hc
  exact ai ▸ hc

lemma Block.outside (h : Block v H) (r : Row H A B C x y z) (e : i ≠ j)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) :
    ∃ k, Trio i j k ∧ Likes v {A} k ∧ v k {C} ≤ v k ∅ ∧ v k {B,y} ≤ v k ∅ := by
  obtain ⟨k,u,w,p⟩ := h.union r.a r.c r.ac i j
  have t : Trio i j k := ⟨e,u.symm,w.symm⟩
  have c : ¬ Likes v {C} k := h.distinct r t hi hj
  have hd := h.forced r.swapA.swapX e.symm hj hi
  exact ⟨k,t,p.resolve_right c,le_of_not_gt c,le_of_not_gt fun n =>
    h.distinct r t.back hi n hd⟩

lemma Block.noTop (h : Block v H) (r : Row H A B C x y z) (e : i ≠ j)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) (d : I) (hd : d = i ∨ d = j)
    (hf : Lead v {A,x} {B,y} {C} d) : False := by
  obtain ⟨m,hm,hp⟩ := h.many r.c d
  have q : m = i ∨ m = j := by
    by_cases u : m = i
    · exact .inl u
    exact .inr (by
      by_contra w
      exact h.distinct r ⟨e,(Ne.symm u),(Ne.symm w)⟩ hi hj hp)
  obtain ⟨k,t,hb,hc,_⟩ := h.outside r.swapA.swapX e.symm hj hi
  by_cases n : v k ∅ < v k {A,x,z}
  · exact h.left r t.rev.back
      ⟨h.soft r.b r.y0 n.le,drop1 C n.le,.inl n.le⟩
      ⟨h.soft3 r.a r.x0 r.z0 hj.le,drop1 C hj.le,.inl hj.le⟩ (h.forced r e hi hj)
  have s : Trio d k m := by
    have := t.ik
    have := t.jk
    constructor <;> grind [Trio]
  exact h.left r s (keep3 (apart r.a r.z0) r.xz hf)
    (keep2 (apart r.b r.y0) ⟨hb,(le_of_not_gt n).trans hb.le,hc.trans hb.le⟩) hp

lemma Block.noPair (h : Block v H) (r : Row H A B C x y z) (e : i ≠ j)
    (hi : Likes v {A,x} i) (hj : Likes v {B,y} j) : False := by
  obtain ⟨k,t,ha,_,hb⟩ := h.outside r e hi hj
  have hc := h.forced r e hi hj
  have hx : v k {C,z} ≤ v k ∅ := by
    by_contra! n
    exact h.three r t (h.pos r.b r.c r.y0 r.z0 hi.le)
      (h.pos r.a r.c r.x0 r.z0 hj.le) (h.pos r.a r.b r.x0 r.y0 n.le)
  have nt : ¬(v i {A,x} ≤ v i {C} ∧ v i {B,y} ≤ v i {C}) := by
    rintro ⟨p,q⟩
    exact h.three r t.rev
      (keep2 (apart r.a r.x0) ⟨ha,hb.trans ha.le,hx.trans ha.le⟩)
      (h.pos r.a r.c r.x0 r.z0 hj.le) (keep2 (apart r.c r.z0) ⟨hc,p,q⟩)
  rcases le_total (v i {B,y}) (v i {A,x}) with b|b
  · rcases le_total (v i {C}) (v i {A,x}) with c|c
    · exact h.noTop r e hi hj i (.inl rfl) ⟨hi,b,c⟩
    exact nt ⟨c,b.trans c⟩
  rcases le_total (v i {C}) (v i {B,y}) with c|c
  · exact h.noTop r.swapA.swapX e.symm hj hi i (.inr rfl)
      ⟨hi.trans_le b,b,c⟩
  exact nt ⟨b.trans c,c⟩

def Active (v : Values) (A x : G) := ∃ i, Likes v {A,x} i

lemma Block.lane (h : Block v H) (r : Row H A B C x y z) :
    Active v A x ∨ Active v B y ∨ Active v C z := by
  by_contra! u
  obtain ⟨f,e,d⟩ := h.mat 0
  have t : Trio (f A) (f B) (f C) :=
    ⟨fun q => r.ab (e r.a r.b q),fun q => r.ac (e r.a r.c q),fun q => r.bc (e r.b r.c q)⟩
  have a (i) : v i {A,x} ≤ v i ∅ := le_of_not_gt fun q => u.1 ⟨i,q⟩
  have b (i) : v i {B,y} ≤ v i ∅ := le_of_not_gt fun q => u.2.1 ⟨i,q⟩
  have c (i) : v i {C,z} ≤ v i ∅ := le_of_not_gt fun q => u.2.2 ⟨i,q⟩
  exact h.three r t
    (keep2 (apart r.a r.x0) ⟨(d A r.a).2,(b _).trans (d A r.a).2.le,(c _).trans (d A r.a).2.le⟩)
    (keep2 (apart r.b r.y0) ⟨(d B r.b).2,(a _).trans (d B r.b).2.le,(c _).trans (d B r.b).2.le⟩)
    (keep2 (apart r.c r.z0) ⟨(d C r.c).2,(a _).trans (d C r.c).2.le,(b _).trans (d C r.c).2.le⟩)

lemma Block.another (h : Block v H) (r : Row H A B C x y z)
    (hi : Likes v {A,x} i) : ∃ j, j ≠ i ∧ Likes v {A,x} j := by
  by_contra n
  obtain ⟨j,k,t,hj,hk⟩ := h.two r.b r.c r.bc i
  have a (d : I) (e : i ≠ d) : v d {A,x} ≤ v d ∅ :=
    le_of_not_gt fun q => n ⟨d,e.symm,q⟩
  have b : v k {B,y} ≤ v k ∅ := le_of_not_gt fun q => h.noPair r t.ik hi q
  have c : v j {C,z} ≤ v j ∅ := le_of_not_gt fun q => h.noPair r.swapB.swapY t.ij hi q
  exact h.three r t (h.pos r.b r.c r.y0 r.z0 hi.le)
    (keep2 (apart r.b r.y0) ⟨hj,(a j t.ij).trans hj.le,c.trans hj.le⟩)
    (keep2 (apart r.c r.z0) ⟨hk,(a k t.ik).trans hk.le,b.trans hk.le⟩)

lemma Block.pop (h : Block v H) (r : Row H A B C x y z) (a : Active v A x) :
    Many (Likes v {A,x}) := by
  obtain ⟨i,hi⟩ := a
  intro j
  by_cases e : i = j
  · subst j; exact h.another r hi
  exact ⟨i,e,hi⟩

lemma Block.quiet (h : Block v H) (r : Row H A B C x y z) (a : Active v A x) (i : I) :
    v i {B,y} ≤ v i ∅ := by
  obtain ⟨j,e,d⟩ := h.pop r a i
  exact le_of_not_gt fun q => h.noPair r e d q

lemma Block.cross (h : Block v H) (r : Row H A B C x y z) (a : Active v A x) :
    ¬ Active v B y := fun ⟨i,q⟩ => (not_lt_of_ge (h.quiet r a i)) q

def Eligible (v : Values) (A x B y : G) (i : I) :=
  Likes v {B} i ∧ (v i {A,x} ≤ v i {B} ∨ v i {x} ≤ v i {B,y})

lemma Block.demand (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (t : Trio i j k) (p : Likes v {A,x} i)
    (q : Eligible v A x B y j) (s : Eligible v A x C z k) : False := by
  apply h.three r t (h.pos r.b r.c r.y0 r.z0 p.le)
  · refine ⟨?_,take2 (apart r.b r.y0) ((h.quiet r.swapB.swapY a j).trans q.1.le),
      take2 (apart r.b r.y0) q.1.le⟩
    exact q.2.elim (take2 (apart r.b r.y0)) (drop2 (apart r.a r.x0))
  · refine ⟨?_,take2 (apart r.c r.z0) ((h.quiet r a k).trans s.1.le),
      take2 (apart r.c r.z0) s.1.le⟩
    exact s.2.elim (take2 (apart r.c r.z0)) (drop2 (apart r.a r.x0))

lemma Block.common (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (e : j ≠ k) (q : Eligible v A x B y j) (s : Eligible v A x C z k) : False := by
  obtain ⟨i,f,g,hb⟩ := h.union r.b r.c r.bc j k
  by_cases p : v i ∅ < v i {A,x}
  · exact h.demand r a ⟨f,g,e⟩ p q s
  rcases hb with b|c
  · obtain ⟨l,d,hl⟩ := h.pop r a k
    by_cases u : l = i
    · subst l; exact p hl
    exact h.demand r a ⟨u,d,g⟩ hl ⟨b,.inl ((le_of_not_gt p).trans b.le)⟩ s
  obtain ⟨l,d,hl⟩ := h.pop r a j
  by_cases u : l = i
  · subst l; exact p hl
  exact h.demand r a ⟨d,u,f.symm⟩ hl q ⟨c,.inl ((le_of_not_gt p).trans c.le)⟩

def Prefer (v : Values) (B C : G) (i : I) :=
  Likes v {B} i ∧ v i {C} ≤ v i {B}

def Enlarge (v : Values) (A x z C : G) (i : I) :=
  Likes v {A,x,z} i ∨ (Likes v {A,x} i ∧ v i {C} ≤ v i {A,x})

def Push (v : Values) (A B x y z : G) (k : I) :=
  v k {B} < v k {A,x,z} ∧ v k {B,y} < v k {A,z}

lemma preferElse (p : Likes v {B} i ∨ Likes v {C} i)
    (n : ¬ Prefer v B C i) : Prefer v C B i := by
  have q : v i {B} ≤ v i {C} := by
    by_contra! w
    exact n ⟨p.elim id (fun h => h.trans w),w.le⟩
  exact ⟨p.elim (fun h => h.trans_le q) id,q⟩

lemma Block.push (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (p : Prefer v B C k) (t : Trio i k j) (d : Enlarge v A x z C i) (c : Likes v {C} j) :
    Push v A B x y z k := by
  have g : Good (v i) {A,x,z} {B,y} {C} ∅ := by
    rcases d with q|⟨q,u⟩
    · exact ⟨h.soft r.b r.y0 q.le,drop1 C q.le,.inl q.le⟩
    exact keep3 (apart r.a r.z0) r.xz ⟨q,(h.quiet r a i).trans q.le,u⟩
  have e := apart r.b r.y0
  have bad (u : Pass (v k) {B,y} {A,x,z}) :=
    h.left r t g ⟨u,take2 e p.2,take2 e p.1.le⟩ c
  exact ⟨lt_of_not_ge fun u => bad (take2 e u),
    lt_of_not_ge fun u => bad (dropMid (apart r.a r.x0) r.xz u)⟩

lemma Block.enlarge (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (p : Prefer v B C k) : Enlarge v A x z C k := by
  by_contra n
  have b : Eligible v A x B y k := by
    refine ⟨p.1,.inl (le_of_not_gt fun g => ?_)⟩
    exact n (.inr ⟨p.1.trans g,p.2.trans g.le⟩)
  obtain ⟨i,f,c⟩ := h.many r.c k
  have w : v i {C} < v i {A,x} := lt_of_not_ge fun u =>
    h.common r a f.symm b ⟨c,.inl u⟩
  have g : Enlarge v A x z C i := .inr ⟨c.trans w,w.le⟩
  have e (j) (d : j ≠ k) (u : j ≠ i) (l : Likes v {C} j) : False :=
    n (.inl (p.1.trans (h.push r a p ⟨f,u.symm,d.symm⟩ g l).1))
  have ck : Likes v {C} k := by
    obtain ⟨j,u,hj⟩ := h.many r.c i
    by_cases d : j = k
    · exact d ▸ hj
    exact (e j d u hj).elim
  have q : Eligible v A x C z k :=
    ⟨ck,.inl (le_of_not_gt fun u => n (.inr ⟨ck.trans u,u.le⟩))⟩
  obtain ⟨j,d,u,pj⟩ := h.union r.b r.c r.bc k i
  have nc : ¬ Likes v {C} j := e j d u
  have bj := pj.resolve_right nc
  have wj : v j {B} < v j {A,x} := lt_of_not_ge fun v' =>
    h.common r a d ⟨bj,.inl v'⟩ q
  have gj : Enlarge v A x z C j :=
    .inr ⟨bj.trans wj,(le_of_not_gt nc).trans (bj.trans wj).le⟩
  exact n (.inl (p.1.trans (h.push r a p ⟨d,u,f.symm⟩ gj c).1))

lemma Block.pushTwo (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (p : Prefer v B C k) (e : i ≠ k) (q : Prefer v B C i) :
    Push v A B x y z k := by
  obtain ⟨j,d,c⟩ := h.many r.c k
  by_cases g : i = j
  · subst j
    obtain ⟨l,u,w,t⟩ := h.union r.b r.c r.bc k i
    by_cases s : Likes v {C} l
    · exact h.push r a p ⟨e,w.symm,u.symm⟩ (h.enlarge r a q) s
    have b := t.resolve_right s
    have pl : Prefer v B C l := ⟨b,(le_of_not_gt s).trans b.le⟩
    exact h.push r a p ⟨u,w,e.symm⟩ (h.enlarge r a pl) c
  exact h.push r a p ⟨e,g,d.symm⟩ (h.enlarge r a q) c

lemma Block.pressure (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (p : Prefer v B C k) : Push v A B x y z k := by
  by_cases s : ∃ i, i ≠ k ∧ Prefer v B C i
  · obtain ⟨i,e,q⟩ := s
    exact h.pushTwo r a p e q
  obtain ⟨i,e,c⟩ := h.many r.c k
  obtain ⟨j,d,u,pj⟩ := h.union r.b r.c r.bc k i
  have pi := preferElse (B:=B) (.inr c) (fun g => s ⟨i,e,g⟩)
  have qj := preferElse pj (fun g => s ⟨j,d,g⟩)
  have gj : Enlarge v A x z C j :=
    .inl (qj.1.trans (h.pushTwo r.swapB a qj u.symm pi).1)
  exact h.push r a p ⟨d,u,e.symm⟩ gj c

lemma Block.lowTop (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v B x)
    (pa : Prefer v A C i) (pb : Prefer v B C i) : False :=
  (h.pressure r a pb).2.not_ge (h.pressure r.swapA.swapY b pa).2.le

lemma Block.lowTwo (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v B x) (c : Active v C x)
    (pa : Likes v {A} i) (pb : Likes v {B} i) : False := by
  rcases le_total (v i {A}) (v i {B}) with d|d
  · rcases le_total (v i {C}) (v i {A}) with e|e
    · exact h.lowTop r a b ⟨pa,e⟩ ⟨pb,e.trans d⟩
    exact h.lowTop r.swapA.swapB b c ⟨pb,d⟩ ⟨pa.trans_le e,e⟩
  rcases le_total (v i {C}) (v i {B}) with e|e
  · exact h.lowTop r a b ⟨pa,e.trans d⟩ ⟨pb,e⟩
  exact h.lowTop r.swapB a c ⟨pa,d⟩ ⟨pb.trans_le e,e⟩

lemma Block.low (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v B x) (c : Active v C x) : False := by
  obtain ⟨i,_,p⟩ := h.many r.a 0
  obtain ⟨j,e,q⟩ := h.many r.a i
  obtain ⟨k,_,s⟩ := h.many r.b 0
  obtain ⟨l,f,t⟩ := h.many r.b k
  have ne {u w : I} (pu : Likes v {A} u) (pw : Likes v {B} w) : u ≠ w := by
    rintro rfl
    exact h.lowTwo r a b c pu pw
  have seats : Four i j k l :=
    ⟨⟨e.symm,ne p s,ne q s⟩,ne p t,ne q t,f.symm⟩
  obtain ⟨d,_,w⟩ := h.many r.c 0
  rcases seats.all d with rfl|rfl|rfl|rfl
  · exact h.lowTwo r.swapB a c b p w
  · exact h.lowTwo r.swapB a c b q w
  · exact h.lowTwo r.swapA.swapB b c a s w
  exact h.lowTwo r.swapA.swapB b c a t w

def Weak (v : Values) (A B y x : G) (i : I) :=
  v i {A,B,y} ≤ v i ∅ ∨ v i {B,y} ≤ v i {x}

def Large (v : Values) (A B y : G) (i : I) :=
  Likes v {A,B,y} i ∨ Likes v {A,y} i

def Last (v : Values) (A B C y z : G) (i : I) :=
  Likes v {C} i ∧ (v i {A,B,y} ≤ v i {C} ∨ v i {B,y} ≤ v i {C,z})

lemma Weak.take (d : Weak v A B y x i) (a : A ∈ H) (b : B ∈ H) (f : y ∉ H)
    (e : A ≠ B) : Pass (v i) {x} {A,B,y} :=
  d.elim (single x) (drop3 e (apart a f))

lemma Block.right (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (t : Trio i j k) (w : Large v A B y i) (q : Weak v A B y x j)
    (p : Last v A B C y z k) : False := by
  have y0 (d) := h.quiet r a d
  have z0 (d) := h.quiet r.swapB.swapY a d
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

lemma Four.flip (t : Four i j k l) : Four j i k l := ⟨t.toTrio.flip,t.jl,t.il,t.kl⟩
lemma Four.back (t : Four i j k l) : Four i j l k :=
  ⟨⟨t.ij,t.il,t.jl⟩,t.ik,t.jk,t.kl.symm⟩

lemma Block.tripleOne (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (pk : Weak v A B y x k) (pl : Weak v A B y z l) :
    v i {A,B,y} ≤ v i ∅ ∧ v i {A,y} ≤ v i {C} := by
  have f (w : Likes v {A,B,y} i ∨ v i {C} < v i {A,y}) : False := by
    apply h.play t r.one
    · rcases w with p|p
      · exact ⟨drop1 _ p.le,drop1 _ p.le,drop1 _ p.le⟩
      have e := apart r.b r.y0
      exact ⟨mid3 r.ab e p.le,mid3 r.ab e ((h.lo _ _ r.x0).trans (ci.trans p).le),
        mid3 r.ab e ((h.lo _ _ r.z0).trans (ci.trans p).le)⟩
    · exact ⟨drop3 r.ab (apart r.a r.y0) ((h.quiet r a _).trans cj.le),
        drop1 _ cj.le,drop1 _ cj.le⟩
    · exact ⟨pk.take r.a r.b r.y0 r.ab,single _ nk,single _ (h.lo _ _ r.z0)⟩
    exact ⟨pl.take r.a r.b r.y0 r.ab,single _ nl,single _ (h.lo _ _ r.x0)⟩
  exact ⟨le_of_not_gt (fun d => f (.inl d)),le_of_not_gt (fun d => f (.inr d))⟩

lemma Block.noSplit (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v A y) (c : Active v A z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (pk : Weak v A B y x k) (pl : Weak v A B y z l) : False := by
  obtain ⟨f,g⟩ := h.tripleOne r a t ci cj nk nl pk pl
  obtain ⟨d,u,w,hb⟩ := h.union r.b r.c r.bc i j
  have nd : v d {C} ≤ v d ∅ := by
    rcases t.all d with e|e|e|e <;> subst d
    · exact (u rfl).elim
    · exact (w rfl).elim
    · exact nk
    exact nl
  have bd := hb.resolve_right (not_lt_of_ge nd)
  have p : Likes v {A,y} d := by
    by_contra n
    exact h.common r.swapX b u ⟨bd,.inl ((le_of_not_gt n).trans bd.le)⟩ ⟨ci,.inl g⟩
  rcases t.all d with e|e|e|e <;> subst d
  · exact (u rfl).elim
  · exact (w rfl).elim
  · exact h.right r.swapZ c ⟨t.kl,t.ik.symm,t.il.symm⟩ (.inr p) pl ⟨ci,.inl (f.trans ci.le)⟩
  exact h.right r a ⟨t.kl.symm,t.il.symm,t.ik.symm⟩ (.inr p) pk ⟨ci,.inl (f.trans ci.le)⟩

lemma moreFour (e : i ≠ j) : ∃ k l, Four i j k l := by
  obtain ⟨k,hk,hl⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k by decide +kernel) i j
  obtain ⟨l,t⟩ := (show Trio i j k from ⟨e,hk,hl⟩).more
  exact ⟨k,l,t⟩

lemma Block.pivot (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v A y) (c : Active v A z)
    (e : i ≠ j) (p : v i {B,y} ≤ v i {x}) (cj : Likes v {C} j)
    (q : v j {B,y} ≤ v j {C,z}) : False := by
  have pi : Weak v A B y x i := .inr p
  have qj : Last v A B C y z j := ⟨cj,.inr q⟩
  have small (d) (u : i ≠ d) (w : j ≠ d) : ¬ Large v A B y d :=
    fun g => h.right r a ⟨u.symm,w.symm,e⟩ g pi qj
  obtain ⟨d,u,hd⟩ := h.pop r.swapX b i
  have dj : j = d := by
    by_contra w
    exact small d u.symm w (.inr hd)
  subst d
  have miss (d) (u : i ≠ d) (w : j ≠ d) : v d {C} ≤ v d ∅ := by
    by_contra! z1
    have t : v d {A,B,y} ≤ v d ∅ := le_of_not_gt fun g => small d u w (.inl g)
    exact h.right r a ⟨e.symm,w,u⟩ (.inr hd) pi ⟨z1,.inl (t.trans z1.le)⟩
  obtain ⟨m,u,cm⟩ := h.many r.c j
  have mi : i = m := by
    by_contra g
    exact not_lt_of_ge (miss m g u.symm) cm
  subst m
  obtain ⟨k,l,t⟩ := moreFour e
  exact h.noSplit r a b c t cm cj (miss k t.ik t.jk) (miss l t.il t.jl)
    (.inl (le_of_not_gt fun g => small k t.ik t.jk (.inl g)))
    (.inl (le_of_not_gt fun g => small l t.il t.jl (.inl g)))

lemma serial (a b c d e f : ℝ) :
    (a ≤ b ∧ d ≤ f) ∨ (a ≤ c ∧ d ≤ e) ∨ (b ≤ a ∧ e ≤ f) ∨
    (b ≤ c ∧ e ≤ d) ∨ (c ≤ a ∧ f ≤ e) ∨ (c ≤ b ∧ f ≤ d) := by
  rcases le_total a b with p|p
  · rcases le_total b c with q|q
    · rcases le_total d e with m|m
      · exact .inr (.inl ⟨p.trans q,m⟩)
      exact .inr (.inr (.inr (.inl ⟨q,m⟩)))
    rcases le_total d f with m|m
    · exact .inl ⟨p,m⟩
    exact .inr (.inr (.inr (.inr (.inr ⟨q,m⟩))))
  rcases le_total a c with q|q
  · rcases le_total d e with m|m
    · exact .inr (.inl ⟨q,m⟩)
    exact .inr (.inr (.inr (.inl ⟨p.trans q,m⟩)))
  rcases le_total e f with m|m
  · exact .inr (.inr (.inl ⟨p,m⟩))
  exact .inr (.inr (.inr (.inr (.inl ⟨q,m⟩))))

lemma Block.uncommon (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v A y) (c : Active v A z)
    (e : i ≠ j) (bi : Likes v {B} i) (ci : Likes v {C} i)
    (bj : Likes v {B} j) (cj : Likes v {C} j) : False := by
  rcases serial (v i {x}) (v i {B,y}) (v i {C,z}) (v j {x}) (v j {B,y}) (v j {C,z})
    with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact h.common r a e ⟨bi,.inr p⟩ ⟨cj,.inr q⟩
  · exact h.common r a e.symm ⟨bj,.inr q⟩ ⟨ci,.inr p⟩
  · exact h.pivot r a b c e p cj q
  · exact h.pivot r a b c e.symm q ci p
  · exact h.pivot r.swapB.swapY a c b e p bj q
  exact h.pivot r.swapB.swapY a c b e.symm q bi p

lemma Block.double (h : Block v H) (r : Row H A B C x y z) (a : Active v A x)
    (t : Four i j k l) (p : Likes v {A,x} i) (cj : Likes v {C} j)
    (nl : v l {C} ≤ v l ∅) (pk : v k {C} ≤ v k {B}) (qx : v k {x} ≤ v k {B,y})
    (qz : v k {z} ≤ v k {B} ∨ v k {z} ≤ v k {B,y}) (ql : v l {x} ≤ v l {z}) :
    False := by
  have e := apart r.a r.x0
  have f := apart r.b r.y0
  apply h.play t r.two
  · exact ⟨drop1 _ p.le,h.soft r.b r.y0 p.le,drop1 _ p.le⟩
  · exact ⟨h.soft r.a r.x0 cj.le,h.soft r.b r.y0 cj.le,drop1 _ cj.le⟩
  · exact ⟨drop2 e qx,take2 f pk,qz.elim (take2 f) (fun d => .inl d)⟩
  exact ⟨drop2 e ql,single _ nl,single _ (h.quiet r a _)⟩

lemma Block.blocking (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) (q : v k {x} ≤ v k {B,y}) : v l {z} < v l {x} := by
  by_contra! f
  have pk := nk.trans bk.le
  have qz := (h.lo k z r.z0).trans bk.le
  by_cases d : v i ∅ < v i {A,x}
  · exact h.double r a t d cj nl pk q (.inl qz) f
  exact h.common r a t.ik.symm ⟨bk,.inr q⟩ ⟨ci,.inl ((le_of_not_gt d).trans ci.le)⟩

lemma Block.middle (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (c : Active v A z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) : v k {B,y} ≤ v k {x} ∨ v k {B,y} ≤ v k {z} := by
  by_contra! f
  exact (h.blocking r a t ci cj nk nl bk f.1.le).not_ge
    (h.blocking r.swapZ c t ci cj nk nl bk f.2.le).le

lemma Block.lastChoice (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (bi : Likes v {B} i) (f : v l {C} ≤ v l {B})
    (u : v l {x} ≤ v l {B,y}) (w : v l {z} ≤ v l {B,y}) (o : v k {x} ≤ v k {z}) :
    False := by
  by_cases g : v i ∅ < v i {A,x}
  · exact h.double r a t.back g cj nk f u (.inr w) o
  by_cases d : v j ∅ < v j {A,x}
  · exact h.double r a t.flip.back d ci nk f u (.inr w) o
  exact h.common r a t.ij ⟨bi,.inl ((le_of_not_gt g).trans bi.le)⟩
    ⟨cj,.inl ((le_of_not_gt d).trans cj.le)⟩

lemma Block.last (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v A y) (c : Active v A z)
    (t : Four i j k l) (ci : Likes v {C} i) (cj : Likes v {C} j)
    (nk : v k {C} ≤ v k ∅) (nl : v l {C} ≤ v l ∅)
    (bk : Likes v {B} k) (bl : Likes v {B} l ∨ (Likes v {B} i ∧ v l {C} ≤ v l {B})) :
    False := by
  have mk := h.middle r a c t ci cj nk nl bk
  have ml : v l {B,y} ≤ v l {x} ∨ v l {B,y} ≤ v l {z} := by
    rcases bl with d|⟨d,f⟩
    · exact h.middle r a c t.back ci cj nl nk d
    by_contra! p
    rcases le_total (v k {x}) (v k {z}) with q|q
    · exact h.lastChoice r a t ci cj nk d f p.1.le p.2.le q
    exact h.lastChoice r.swapZ c t ci cj nk d f p.2.le p.1.le q
  have xz (u : v k {B,y} ≤ v k {x}) (w : v l {B,y} ≤ v l {z}) : False :=
    h.noSplit r a b c t ci cj nk nl (.inr u) (.inr w)
  have zx (u : v k {B,y} ≤ v k {z}) (w : v l {B,y} ≤ v l {x}) : False :=
    h.noSplit r.swapZ c b a t ci cj nk nl (.inr u) (.inr w)
  rcases mk with u|u
  · have w := ml.resolve_right (xz u)
    have d := le_of_not_ge (fun g => zx g w)
    have f := h.blocking r.swapZ c t ci cj nk nl bk d
    exact xz u (w.trans f.le)
  have w := ml.resolve_left (zx u)
  have d := le_of_not_ge (fun g => xz g w)
  have f := h.blocking r a t ci cj nk nl bk d
  exact zx u (w.trans f.le)

lemma Block.high (h : Block v H) (r : Row H A B C x y z)
    (a : Active v A x) (b : Active v A y) (c : Active v A z) : False := by
  by_cases both : ∃ i, Likes v {B} i ∧ Likes v {C} i
  · obtain ⟨i,bi,ci⟩ := both
    obtain ⟨j,u,cj⟩ := h.many r.c i
    obtain ⟨k,w,bk⟩ := h.many r.b i
    have no (d : I) (e : d ≠ i) := h.uncommon r a b c e.symm bi ci
    have nj : v j {B} ≤ v j ∅ := le_of_not_gt fun g => no j u g cj
    have nk : v k {C} ≤ v k ∅ := le_of_not_gt (no k w bk)
    have f : j ≠ k := by
      rintro rfl
      exact (not_lt_of_ge nj) bk
    obtain ⟨l,t⟩ := (show Trio i j k from ⟨u.symm,w.symm,f⟩).more
    have s : Four i k j l := ⟨t.toTrio.back,t.il,t.kl,t.jl⟩
    by_cases bl : Likes v {B} l
    · exact h.last r a b c t ci cj nk (le_of_not_gt (no l t.il.symm bl)) bk (.inl bl)
    by_cases cl : Likes v {C} l
    · exact h.last r.swapB a b c s bi bk nj (le_of_not_gt bl) cj (.inl cl)
    rcases le_total (v l {C}) (v l {B}) with q|q
    · exact h.last r a b c t ci cj nk (le_of_not_gt cl) bk (.inr ⟨bi,q⟩)
    exact h.last r.swapB a b c s bi bk nj (le_of_not_gt bl) cj (.inr ⟨ci,q⟩)
  obtain ⟨i,_,ci⟩ := h.many r.c 0
  obtain ⟨j,e,cj⟩ := h.many r.c i
  obtain ⟨k,_,bk⟩ := h.many r.b 0
  obtain ⟨l,f,bl⟩ := h.many r.b k
  have ne {d g} (p : Likes v {C} d) (q : Likes v {B} g) : d ≠ g := by
    rintro rfl
    exact both ⟨_,q,p⟩
  have t : Four i j k l :=
    ⟨⟨e.symm,ne ci bk,ne cj bk⟩,ne ci bl,ne cj bl,f.symm⟩
  exact h.last r a b c t ci cj (le_of_not_gt fun d => both ⟨k,bk,d⟩)
    (le_of_not_gt fun d => both ⟨l,bl,d⟩) bk (.inl bl)

lemma Block.star (h : Block v H) (r : Row H A B C x y z) (a : Active v A x) : False := by
  have u : Active v A y ∨ Active v B x := by
    rcases h.lane r.swapX with b|b|b
    · exact .inl b
    · exact .inr b
    exact (h.cross r.swapB.swapY a b).elim
  have w : Active v A z ∨ Active v C x := by
    rcases h.lane r.swapZ with c|c|c
    · exact .inl c
    · exact (h.cross r a c).elim
    exact .inr c
  rcases u with b|b <;> rcases w with c|c
  · exact h.high r a b c
  · exact h.cross r.swapX.swapB b c
  · exact h.cross r.swapZ.swapY c b
  exact h.low r a b c

lemma Block.endgame (h : Block v H) (r : Row H A B C x y z) : False := by
  rcases h.lane r with a|b|c
  · exact h.star r a
  · exact h.star r.swapA.swapX b
  exact h.star r.swapB.swapA.swapZ c

end EfEnd

open EfEnd Finset Ef1SmallPairs in
theorem ef1_four_star_endgame (v : Fin 4 → Finset (Fin (4+2)) → ℝ)
    (H : Finset (Fin (4+2))) (hH : H.card = 3) (hL : ∀ i x, x ∉ H → v i {x} ≤ v i ∅)
    (hP : ∀ i x y, x ∉ H → y ∉ H → v i {x,y} ≤ v i ∅)
    (hM : ∀ i, ∃ f : Fin (4+2) → Fin 4, Set.InjOn f H ∧
      ∀ x ∈ H, f x ≠ i ∧ v (f x) ∅ < v (f x) {x}) : Solution v := by
  by_contra n
  have h : Block v H := ⟨⟨hL,hM,n⟩,hP⟩
  have hs : (univ \ H).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _),hH]
    simp
  obtain ⟨A,B,C,ab,ac,bc,e⟩ := card_eq_three.mp hH
  obtain ⟨x,y,z,xy,xz,yz,d⟩ := card_eq_three.mp hs
  have hx : x ∉ H := (mem_sdiff.mp (show x ∈ univ \ H by rw [d]; simp)).2
  have hy : y ∉ H := (mem_sdiff.mp (show y ∈ univ \ H by rw [d]; simp)).2
  have hz : z ∉ H := (mem_sdiff.mp (show z ∈ univ \ H by rw [d]; simp)).2
  have r : Row H A B C x y z :=
    ⟨by rw [e]; simp,by rw [e]; simp,by rw [e]; simp,hx,hy,hz,ab,ac,bc,xy,xz,yz⟩
  exact h.endgame r

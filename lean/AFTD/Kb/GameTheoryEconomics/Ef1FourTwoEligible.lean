import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourJointDeficiency
import AFTD.Kb.GameTheoryEconomics.Ef1FourOneFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1FourPositiveUnion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_two_eligible

Topic: fair_division   Node: ed398ae66a7f

Provenance: helper lemma. For the six-item case of OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Auxiliary lemma of the singleton eligibility argument.

Suppose four agents on six items each rank singletons and empty without ties. If exactly two items are above empty or a favorite singleton for someone, complete EF1 holds with at most one deletion total per comparison.
-/

namespace EfLowTwo
open EfRepeat Ef1SmallPairs Finset
variable {v : Profile} {A B C D : Agent} {a b r d x y : Item} {u : Val}

lemma reorder (q : Six a b r d x y) : Six a r d y b x :=
  ⟨q.ac,q.ad,q.ay,q.ab,q.ax,q.cd,q.cy,q.bc.symm,q.cx,q.dy,q.bd.symm,q.dx,
    q.by'.symm,q.xy.symm,q.bx⟩

lemma retain (ab : a ≠ b) (h : Wing u a b ∨ Wing u b a) (hz : Rest a b x) :
    Pass u {a,b} {x} := by
  rcases h with h|h
  · exact own ab (h _ hz.1 hz.2).2
  exact Or.inr (Or.inl ⟨a,by simp,by simpa [ab] using (h _ hz.2 hz.1).2⟩)

structure Stage (v : Profile) (C D : Agent) (a b r d : Item) : Prop where
  low : ∀ i z, Rest a b z → v i {z} ≤ v i ∅
  joint : ∀ i, v i {a,b} ≤ v i ∅
  first : ∀ z, Rest a b z → v C {z} ≤ v C {r}
  second : Pick (v D) a b r d
  cr : v C {a,b} ≤ v C {r}
  dd : v D {a,b} ≤ v D {d}
  no : ¬ Solution v

namespace Stage
variable (p : Stage v C D a b r d)
include p

/-- D chooses d after C's r, B takes y, and A would get x last.
If x is below ab for A, move x to C and give ab to A. -/
lemma last (s : Four A B C D) (q : Six a b r d x y)
    (ha : Wing (v A) a b ∨ Wing (v A) b a) (e : v B {x} ≤ v B {y}) :
    v A {a,b} ≤ v A {x} := by
  apply le_of_not_ge
  intro g
  apply p.no
  exact pairs4 s.middle.back (reorder q)
    ⟨dropPair q.cx g,retain q.ab ha q.X,retain q.ab ha q.W⟩
    ⟨own q.cx p.cr,own q.cx (p.first _ q.X),own q.cx (p.first _ q.W)⟩
    ⟨single _ (p.joint D),dropPair q.cx (p.second _ q.U q.cx.symm),single _ (p.low D _ q.W)⟩
    ⟨single _ (p.joint B),dropPair q.cx e,single _ (p.low B _ q.X)⟩

lemma finish (s : Four A B C D) (q : Six a b r d x y)
    (ha : Wing (v A) a b) (hb : Wing (v B) b a) (e : v B {x} ≤ v B {y}) : False := by
  have ax := p.last s q (Or.inl ha) e
  have by' : v B {a,b} ≤ v B {y} := by
    rcases le_total (v A {y}) (v A {x}) with u|u
    · exact p.last s.front q.back (Or.inr hb) u
    exact (p.last s.front q (Or.inr hb) u).trans e
  apply p.no
  rcases le_total (v A {a}) (v A {b,x}) with h|h
  · exact triple4 s q.back
      ⟨keepTriple q.ab q.ax ((ha _ q.W.1 q.W.2).2.trans h),
        keepTriple q.ab q.ax ((ha _ q.R.1 q.R.2).2.trans h),
        keepTriple q.ab q.ax ((ha _ q.X.1 q.X.2).2.trans h)⟩
      ⟨dropLast q.ax q.bx by',single _ (p.low B _ q.R),single _ (p.low B _ q.X)⟩
      ⟨dropLast q.ax q.bx p.cr,single _ (p.low C _ q.W),single _ (p.low C _ q.X)⟩
      ⟨dropLast q.ax q.bx p.dd,single _ (p.low D _ q.W),single _ (p.low D _ q.R)⟩
  rcases le_total (v B {b}) (v B {a,y}) with k|k
  · exact triple4 s.front q
      ⟨keepSecond q.ab q.by' ((hb _ q.U.2 q.U.1).2.trans k),
        keepSecond q.ab q.by' ((hb _ q.R.2 q.R.1).2.trans k),
        keepSecond q.ab q.by' ((hb _ q.X.2 q.X.1).2.trans k)⟩
      ⟨dropLast q.ay q.by' ax,single _ (p.low A _ q.R),single _ (p.low A _ q.X)⟩
      ⟨dropLast q.ay q.by' p.cr,single _ (p.low C _ q.U),single _ (p.low C _ q.X)⟩
      ⟨dropLast q.ay q.by' p.dd,single _ (p.low D _ q.U),single _ (p.low D _ q.R)⟩
  exact pairs4 s q.back
    ⟨own q.ay h,own q.ay (ha _ q.R.1 q.R.2).2,own q.ay (ha _ q.X.1 q.X.2).2⟩
    ⟨own q.bx k,own q.bx (hb _ q.R.2 q.R.1).2,own q.bx (hb _ q.X.2 q.X.1).2⟩
    ⟨dropPair q.ay (p.first _ q.W),dropPair q.bx (p.first _ q.U),single _ (p.low C _ q.X)⟩
    ⟨dropPair q.ay (p.second _ q.W q.cy.symm),dropPair q.bx (p.second _ q.U q.cx.symm),
      single _ (p.low D _ q.R)⟩

end Stage
end EfLowTwo

open EfRepeat Ef1SmallPairs Finset in
theorem ef1_four_low_joint {v : Profile} {A B C D : Agent} {a b : Item}
    (s : Four A B C D) (ab : a ≠ b)
    (ha : Wing (v A) a b) (hb : Wing (v B) b a)
    (hc : Wing (v C) a b) (hd : Wing (v D) b a)
    (hj : ∀ i, ∃ x, Rest a b x ∧ v i {a,b} ≤ v i {x}) : Solution v := by
  have hlo (i : Agent) (z : Item) (hz : Rest a b z) : v i {z} ≤ v i ∅ := by
    have all : ({A,B,C,D} : Finset Agent) = univ := by
      apply eq_univ_of_card
      simp [Agent,s.ab,s.ac,s.ad,s.bc,s.bd,s.cd]
    have hi : i ∈ ({A,B,C,D} : Finset Agent) := by rw [all]; exact mem_univ _
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with e|e|e|e <;> subst i
    · exact (ha _ hz.1 hz.2).1
    · exact (hb _ hz.2 hz.1).1
    · exact (hc _ hz.1 hz.2).1
    exact (hd _ hz.2 hz.1).1
  have joint (i : Agent) : v i {a,b} ≤ v i ∅ := by
    obtain ⟨x,hx,g⟩ := hj i
    exact g.trans (hlo _ _ hx)
  obtain ⟨r,hr,gr⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v C) {a,b} (card_le_two.trans (by decide))
  obtain ⟨d,hd',gd⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v D) {r,a,b}
    (card_le_three.trans (by decide))
  obtain ⟨x,hx⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {d,r,a,b} (card_le_four.trans (by decide))
  obtain ⟨y,hy⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {x,d,r,a,b} card_le_five
  simp only [mem_insert,mem_singleton,not_or] at hr hd' hx hy
  obtain ⟨ra,rb⟩ := hr
  obtain ⟨dr,da,db⟩ := hd'
  obtain ⟨xd,xr,xa,xb⟩ := hx
  obtain ⟨yx,yd,yr,ya,yb⟩ := hy
  have q : Six a b r d x y := ⟨ab,Ne.symm ra,Ne.symm da,Ne.symm xa,Ne.symm ya,Ne.symm rb,
    Ne.symm db,Ne.symm xb,Ne.symm yb,Ne.symm dr,Ne.symm xr,Ne.symm yr,Ne.symm xd,
    Ne.symm yd,Ne.symm yx⟩
  have pickC (z : Item) (hz : Rest a b z) : v C {z} ≤ v C {r} := gr z (by simp [hz.1,hz.2])
  have pickD : Pick (v D) a b r d := fun z hz e => gd z (by simp [hz.1,hz.2,e])
  have cr : v C {a,b} ≤ v C {r} := by
    obtain ⟨z,hz,g⟩ := hj C
    exact g.trans (pickC _ hz)
  by_contra no
  have dd : v D {a,b} ≤ v D {d} := by
    apply le_of_not_ge
    intro g
    apply no
    exact serial s ab q.ac q.bc (joint A) (joint B) cr
      (fun z za zb zr => ⟨hlo A _ ⟨za,zb⟩,hlo B _ ⟨za,zb⟩,pickC _ ⟨za,zb⟩,
        (pickD _ ⟨za,zb⟩ zr).trans g⟩)
  have p : EfLowTwo.Stage v C D a b r d := ⟨hlo,joint,pickC,pickD,cr,dd,no⟩
  rcases le_total (v B {x}) (v B {y}) with e|e
  · exact p.finish s q ha hb e
  exact p.finish s q.back ha hb e

namespace EfHighTwo
open EfJoint EfRepeat Ef1SmallPairs Finset
variable {v : Profile} {u : Val} {A B C D : Agent} {a b : Item}

lemma cover (s : Four A B C D) (i : Agent) : i = A ∨ i = B ∨ i = C ∨ i = D := by
  have hu : ({A,B,C,D} : Finset Agent) = univ := by
    apply eq_univ_of_card
    simp [Agent,s.ab,s.ac,s.ad,s.bc,s.bd,s.cd]
  have hi : i ∈ ({A,B,C,D} : Finset Agent) := by rw [hu]; exact mem_univ _
  simpa only [mem_insert,mem_singleton] using hi

/-- Label the residual items by their increasing singleton values for the first agent. -/
lemma sorted (ab : a ≠ b) (h : ∀ x y, x ≠ y → u {x} ≠ u {y}) :
    ∃ g : I → Item, (∀ x, Rest a b (g x)) ∧ Function.Injective g ∧
      ∀ x y, x < y → u {g x} ≤ u {g y} := by
  classical
  let R := (univ : Finset Item) \ {a,b}
  have hu : (univ : Finset Item).card = 6 := by simp [Item]
  have ht : ({a,b} : Finset Item).card = 2 := by simp [ab]
  have hr : R.card = 4 := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),hu,ht]
  have inj : Function.Injective (fun z : Item => u {z}) :=
    fun x y e => Classical.byContradiction fun ne => h x y ne e
  let Y := R.image (fun z => u {z})
  have hy : Y.card = 4 := (card_image_of_injective R inj).trans hr
  let e := Y.orderEmbOfFin hy
  have pick (i : I) : ∃ z ∈ R, u {z} = e i := mem_image.mp (Y.orderEmbOfFin_mem hy i)
  choose g hg eq using pick
  refine ⟨g,?_,?_,?_⟩
  · intro i
    have hm := (mem_sdiff.mp (hg i)).2
    simpa only [Rest,mem_insert,mem_singleton,not_or] using hm
  · intro i j he
    apply e.injective
    rw [← eq i,← eq j,he]
  intro i j hlt
  rw [eq i,eq j]
  exact (e.strictMono hlt).le

lemma eraseB {x y : Item} (ab : a ≠ b) (bx : b ≠ x) (h : u {a,x} ≤ u {y}) :
    Pass u {y} {a,b,x} :=
  Or.inr (Or.inr ⟨b,by simp,by rw [erase_insert_of_ne ab]; simpa [bx] using h⟩)

/-- Given acceptable singles against abx, put the triple with the unassigned
observer or switch that observer with the one who can retain ab. -/
lemma triple {x y r t : Item} (s : Four A B C D) (q : Six a b r t y x)
    (low : ∀ i z, Rest a b z → v i {z} ≤ v i ∅)
    (hj : ∃ i, ∀ z, Rest a b z → v i {z} ≤ v i {a,b})
    (ha : Pass (v A) {y} {a,b,x}) (hb : Pass (v B) {r} {a,b,x})
    (hc : Pass (v C) {t} {a,b,x}) : Solution v := by
  have giveTriple {i j k l : Agent} (f : Four i j k l)
      (hi : Pass (v i) {y} {a,b,x}) (hj' : Pass (v j) {r} {a,b,x})
      (hk : Pass (v k) {t} {a,b,x}) (hl : ∀ z, Rest a b z → Pass (v l) {a,b,x} {z}) :
      Solution v :=
    triple4 f.reserve.front q
      ⟨hl _ q.U,hl _ q.R,hl _ q.X⟩
      ⟨hi,single _ (low i _ q.R),single _ (low i _ q.X)⟩
      ⟨hj',single _ (low j _ q.U),single _ (low j _ q.X)⟩
      ⟨hk,single _ (low k _ q.U),single _ (low k _ q.R)⟩
  rcases le_total (v D ∅) (v D {a,b,x}) with e|e
  · exact giveTriple s ha hb hc (fun z _ => dropSingle z e)
  obtain ⟨i,gi⟩ := hj
  have hi (z : Item) (hz : Rest a b z) : Pass (v i) {a,b,x} {z} :=
    keepAB q.ay q.by' (gi z hz)
  rcases cover s i with g|g|g|g <;> subst i
  · exact giveTriple s.reserve.front.middle.back (single _ e) hb hc hi
  · exact giveTriple s.reserve.back ha (single _ e) hc hi
  · exact giveTriple s.back ha hb (single _ e) hi
  exact giveTriple s ha hb hc hi

def label (a b : Item) (i : I) (w : Bool) : Item :=
  if i.val < 2 then (if w then a else b) else (if w then b else a)

structure Scene (v : Profile) (a b : Item) where
  ab : a ≠ b
  f : I → Agent
  g : I → Item
  fi : Function.Injective f
  gi : Function.Injective g
  rest : ∀ x, Rest a b (g x)
  order : ∀ x y : I, x < y → v (f 0) {g x} ≤ v (f 0) {g y}
  left : ∀ i : I, i.val < 2 → Wing (v (f i)) a b
  right : ∀ i : I, 2 ≤ i.val → Wing (v (f i)) b a
  low : ∀ i z, Rest a b z → v i {z} ≤ v i ∅
  strict : ∀ i x y, x ≠ y → v i {x} ≠ v i {y}
  joint : ∃ i, ∀ z, Rest a b z → v i {z} ≤ v i {a,b}
  no : ¬ Solution v

namespace Scene
variable (p : Scene v a b)

def bundle (i x : I) (w : Bool) : Bag := {label a b i w,p.g x}

def L (i x y : I) : Prop := v (p.f i) {p.g x} ≤ v (p.f i) {p.g y}
def U (i x y : I) : Prop :=
  v (p.f i) (p.bundle i x true) ≤ v (p.f i) {p.g y} ∨
  v (p.f i) (p.bundle i x false) ≤ v (p.f i) {p.g y}
def H (i x : I) : Prop :=
  ∀ y, y ≠ x → v (p.f i) {p.g y} < v (p.f i) (p.bundle i x false)
def Q (i x : I) : Prop := v (p.f i) (p.bundle i x true) ≤ v (p.f i) ∅
def F (i x y : I) (w : Bool) : Prop := Pass (v (p.f i)) {p.g y} (p.bundle i x w)

include p

lemma agents {i j k l : I} (s : Four i j k l) : Four (p.f i) (p.f j) (p.f k) (p.f l) :=
  ⟨p.fi.ne s.ab,p.fi.ne s.ac,p.fi.ne s.ad,p.fi.ne s.bc,p.fi.ne s.bd,p.fi.ne s.cd⟩

lemma six {x y r t : I} (q : Four x y r t) :
    Six a b (p.g r) (p.g t) (p.g x) (p.g y) :=
  ⟨p.ab,(p.rest r).1.symm,(p.rest t).1.symm,(p.rest x).1.symm,(p.rest y).1.symm,
    (p.rest r).2.symm,(p.rest t).2.symm,(p.rest x).2.symm,(p.rest y).2.symm,p.gi.ne q.cd,
    p.gi.ne q.ac.symm,p.gi.ne q.bc.symm,p.gi.ne q.ad.symm,p.gi.ne q.bd.symm,p.gi.ne q.ab⟩

lemma sep (i x : I) (w : Bool) : label a b i w ≠ p.g x := by
  cases w <;> by_cases e : i.val < 2 <;>
    simp [label,e,(p.rest x).1.symm,(p.rest x).2.symm]

lemma below {i x : I} (h : ¬ p.H i x) :
    ∃ y, y ≠ x ∧ v (p.f i) (p.bundle i x false) ≤ v (p.f i) {p.g y} := by
  by_contra g
  apply h
  intro y ne
  exact lt_of_not_ge (fun e => g ⟨y,ne,e⟩)

lemma noH (i x y r t : I) (q : Four x y r t) (h : ¬ p.H i x)
    (ny : ¬ p.U i x y) (nr : ¬ p.U i x r) (nt : ¬ p.U i x t) : False := by
  obtain ⟨z,ne,g⟩ := p.below h
  have ok : p.U i x z := Or.inr g
  rcases cover q z with e|e|e|e <;> subst z
  · exact ne rfl
  · exact ny ok
  · exact nr ok
  exact nt ok

lemma singleTriple {i x y : I} (u : p.U i x y) :
    Pass (v (p.f i)) {p.g y} {a,b,p.g x} := by
  unfold U at u
  by_cases e : i.val < 2
  · simp [bundle,label,e] at u
    exact u.elim (eraseB p.ab (p.rest x).2.symm) (dropTriple p.ab (p.rest x).1.symm)
  simp [bundle,label,e] at u
  exact u.elim (dropTriple p.ab (p.rest x).1.symm) (eraseB p.ab (p.rest x).2.symm)

lemma miss (i j k l x y r t : I) (s : Four i j k l) (q : Four x y r t)
    (hi : p.U i x y) (hj : p.U j x r) (hk : p.U k x t) : False :=
  p.no (triple (p.agents s) (p.six q).back p.low p.joint
    (p.singleTriple hi) (p.singleTriple hj) (p.singleTriple hk))

/-- Test both orders of the mixed pairs while the singleton holders stay
fixed. If one opposite pair is high, the ordinary owner must fail against
that pair even after its marked item is dropped. -/
lemma split (i j k l x y r t : I) (teams : Teams i j k l) (q : Four x y r t)
    (kx : p.F k x r true) (ky : p.F k y r false)
    (lx : p.F l x t false) (ly : p.F l y t true) :
    (p.H i y ∨ p.H j x) ∧ (p.H i y → p.H j x → False) ∧
    (p.H i y → p.Q i x ∧ p.U i x y) ∧ (p.H j x → p.Q j y ∧ p.U j y x) := by
  obtain ⟨f,ti,tj,tk,tl⟩ := teams
  have nj : ¬ j.val < 2 := not_lt.mpr tj
  have nl : ¬ l.val < 2 := not_lt.mpr tl
  have s := p.agents f
  have d := p.six q
  have ma (z : I) : v (p.f i) {p.g z} ≤ v (p.f i) {a} :=
    (p.left i ti _ (p.rest z).1 (p.rest z).2).2
  have mb (z : I) : v (p.f j) {p.g z} ≤ v (p.f j) {b} :=
    (p.right j tj _ (p.rest z).2 (p.rest z).1).2
  have ck : Fine (v (p.f k)) {p.g r} {a,p.g x} {b,p.g y} {p.g t} :=
    ⟨by simpa [F,bundle,label,tk] using kx,by simpa [F,bundle,label,tk] using ky,
      single _ (p.low _ _ d.X)⟩
  have cl : Fine (v (p.f l)) {p.g t} {a,p.g x} {b,p.g y} {p.g r} :=
    ⟨by simpa [F,bundle,label,nl] using lx,by simpa [F,bundle,label,nl] using ly,
      single _ (p.low _ _ d.R)⟩
  have ordinary (ei : Pass (v (p.f i)) {a,p.g x} {b,p.g y})
      (ej : Pass (v (p.f j)) {b,p.g y} {a,p.g x}) : False :=
    p.no (pairs4 s d
      ⟨ei,own d.ax (ma r),own d.ax (ma t)⟩
      ⟨ej,own d.by' (mb r),own d.by' (mb t)⟩ ck cl)
  have takeI (h : ¬ p.H i y) : Pass (v (p.f i)) {a,p.g x} {b,p.g y} := by
    obtain ⟨z,_,e⟩ := p.below h
    apply own d.ax
    simpa [bundle,label,ti] using e.trans (ma z)
  have takeJ (h : ¬ p.H j x) : Pass (v (p.f j)) {b,p.g y} {a,p.g x} := by
    obtain ⟨z,_,e⟩ := p.below h
    apply own d.by'
    simpa [bundle,label,nj] using e.trans (mb z)
  have swap (hi : p.H i y) (hj : p.H j x) : False := by
    have leftHigh (z : I) (hz : z ≠ y) : v (p.f i) {p.g z} ≤ v (p.f i) {b,p.g y} := by
      simpa [bundle,label,ti] using (hi z hz).le
    have rightHigh (z : I) (hz : z ≠ x) : v (p.f j) {p.g z} ≤ v (p.f j) {a,p.g x} := by
      simpa [bundle,label,nj] using (hj z hz).le
    exact p.no (pairs4 s.front d
      ⟨dropPair d.by' (rightHigh y q.ab.symm),Or.inl (rightHigh r q.ac.symm),
        Or.inl (rightHigh t q.ad.symm)⟩
      ⟨dropPair d.ax (leftHigh x q.ab),Or.inl (leftHigh r q.bc.symm),
        Or.inl (leftHigh t q.bd.symm)⟩ ck cl)
  refine ⟨?_,swap,?_,?_⟩
  · by_cases hi : p.H i y
    · exact Or.inl hi
    exact Or.inr (Classical.byContradiction fun hj => ordinary (takeI hi) (takeJ hj))
  · intro hi
    have e : v (p.f i) {a,p.g x} ≤ v (p.f i) {p.g y} :=
      le_of_not_ge (fun g => ordinary (dropPair d.by' g) (takeJ (swap hi)))
    have w : v (p.f i) (p.bundle i x true) ≤ v (p.f i) {p.g y} := by
      simpa [bundle,label,ti] using e
    exact ⟨w.trans (p.low _ _ d.W),Or.inl w⟩
  intro hj
  have e : v (p.f j) {b,p.g y} ≤ v (p.f j) {p.g x} :=
    le_of_not_ge (fun g => ordinary (takeI (fun hi => swap hi hj)) (dropPair d.ax g))
  have w : v (p.f j) (p.bundle j y true) ≤ v (p.f j) {p.g x} := by
    simpa [bundle,label,nj] using e
  exact ⟨w.trans (p.low _ _ d.U),Or.inl w⟩

def data : Data where
  L := p.L
  U := p.U
  H := p.H
  Q := p.Q
  F := p.F
  rev := by
    intro i x y ne
    have e := p.strict (p.f i) _ _ (p.gi.ne ne)
    unfold L
    exact ⟨fun h g => e (le_antisymm h g),fun g => le_of_not_ge g⟩
  trans := by
    intro i x y z
    unfold L
    exact le_trans
  order := p.order
  noH := p.noH
  up := by
    intro i x y z u l
    rcases u with u|u
    · exact Or.inl (u.trans l)
    exact Or.inr (u.trans l)
  cheap := by
    intro i x y ne u h
    rcases u with u|u
    · exact u.trans (p.low _ _ (p.rest y))
    exact ((not_lt_of_ge u) (h y ne.symm)).elim
  via := fun i x y w _ h => dropPair (u:=v (p.f i)) (P:={p.g y}) (p.sep i x w) h
  own := fun i _ y _ h => single (u:=v (p.f i)) (p.g y) h
  other := by
    intro i x y _ h
    obtain ⟨z,_,e⟩ := p.below h
    exact single (p.g y) (e.trans (p.low _ _ (p.rest z)))
  miss := p.miss
  split := p.split

end Scene
end EfHighTwo

open EfHighTwo EfJoint EfRepeat Ef1SmallPairs in
theorem ef1_four_high_joint {v : Profile} {A B C D : Agent} {a b : Item}
    (s : Four A B C D) (ab : a ≠ b)
    (ha : Wing (v A) a b) (hb : Wing (v B) b a)
    (hc : Wing (v C) a b) (hd : Wing (v D) b a)
    (hS : ∀ i x y, x ≠ y → v i {x} ≠ v i {y})
    (hj : ∃ i, ∀ x, Rest a b x → v i {x} ≤ v i {a,b}) : Solution v := by
  let f : I → Agent := ![A,C,B,D]
  have fi : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    intro i
    rcases cover s i with e|e|e|e <;> subst i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨3,rfl⟩
  have sideA (i : I) (hi : i.val < 2) : Wing (v (f i)) a b := by
    have e : i = 0 ∨ i = 1 := (show ∀ j : Fin 4, j.val < 2 → j = 0 ∨ j = 1 by decide) i hi
    rcases e with e|e <;> subst i
    · exact ha
    exact hc
  have sideB (i : I) (hi : 2 ≤ i.val) : Wing (v (f i)) b a := by
    have e : i = 2 ∨ i = 3 := (show ∀ j : Fin 4, 2 ≤ j.val → j = 2 ∨ j = 3 by decide) i hi
    rcases e with e|e <;> subst i
    · exact hb
    exact hd
  have low (i : Agent) (z : Item) (hz : Rest a b z) : v i {z} ≤ v i ∅ := by
    rcases cover s i with e|e|e|e <;> subst i
    · exact (ha _ hz.1 hz.2).1
    · exact (hb _ hz.2 hz.1).1
    · exact (hc _ hz.1 hz.2).1
    exact (hd _ hz.2 hz.1).1
  obtain ⟨g,hg,gi,ord⟩ := sorted ab (hS A)
  by_contra no
  let p : EfHighTwo.Scene v a b := ⟨ab,f,g,fi,gi,hg,ord,sideA,sideB,low,hS,hj,no⟩
  exact ef1_four_joint_deficiency p.data

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace EfTriple
open Finset Ef1SmallPairs EfRepeat EfRich

variable {v : Profile} {A B C D : Agent} {a b c d x y : Item} {u : Val}

lemma through {P : Bag} (ab : a ≠ b) (by' : b ≠ y) (h : u {a,y} ≤ u P) :
    Pass u P {a,b,y} :=
  .inr (.inr ⟨b,by simp,by rw [erase_insert_of_ne ab]; simpa [by'] using h⟩)

lemma supportTop (p : Support u b) (z : Item) (g : u {z} ≤ u ∅) : u {z} ≤ u {b} :=
  p.elim (fun e => g.trans e) (fun f => f z)

lemma cap (s : Four A B C D) (t : Six a b c d x y) (no : ¬ Solution v)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (hb : ∀ z, z ≠ a → z ≠ b → v B {z} ≤ v B ∅)
    (hc : ∀ z, z ≠ a → z ≠ b → v C {z} ≤ v C {c})
    (hd : Pick (v D) a b c d)
    (pa : v A {b,y} ≤ v A {a}) (pb : v B {b,y} ≤ v B {x}) :
    v C {b,y} ≤ v C {c} := by
  apply le_of_not_ge
  intro p
  have win (z) (za : z ≠ a) (zb : z ≠ b) : Pass (v C) {b,y} {z} :=
    .inl ((hc z za zb).trans p)
  have wx := (hc x t.ax.symm t.bx.symm).trans p
  have dx := hd x t.U t.cx.symm
  have dy := hd y t.W t.cy.symm
  apply no
  rcases le_total (v D {c}) (v D {d}) with e|e
  · exact stealPick s t ha pa (hb d t.ad.symm t.bd.symm) pb win p wx e dx dy
  exact stealPick s t.middle ha pa (hb c t.ac.symm t.bc.symm) pb win
    ((hc d t.ad.symm t.bd.symm).trans p) wx e (dx.trans e) (dy.trans e)

structure Situation (v : Profile) (A B C D : Agent) (a b c d x y : Item) : Prop where
  s : Four A B C D
  t : Six a b c d x y
  ha : Apex (v A) a
  hb : Apex (v B) a
  hc : Apex (v C) a
  na : Next (v A) a b
  nb : Next (v B) a b
  nc : Next (v C) a c
  hd : Support (v D) b
  da : v D {a} ≤ v D ∅
  lo : ∀ z, Rest a b z → v D {z} ≤ v D ∅
  nd : Pick (v D) a b c d
  no : ¬ Solution v

namespace Situation
variable (p : Situation v A B C D a b c d x y)
include p

lemma front : Situation v B A C D a b c d x y :=
  ⟨p.s.front,p.t,p.hb,p.ha,p.hc,p.nb,p.na,p.nc,p.hd,p.da,p.lo,p.nd,p.no⟩

lemma swap : Situation v A B C D a b c d y x :=
  ⟨p.s,p.t.back,p.ha,p.hb,p.hc,p.na,p.nb,p.nc,p.hd,p.da,p.lo,p.nd,p.no⟩

lemma bestD (z) (e : Rest a b z) : v D {z} ≤ v D {b} :=
  supportTop p.hd _ (p.lo z e)

lemma markC : Fine (v C) {c} {a,x} {b,y} {d} :=
  ⟨dropPair p.t.ax (p.nc.2 x p.t.ax.symm),dropPair p.t.by' (p.nc.2 y p.t.ay.symm),
    .inl (p.nc.2 d p.t.ad.symm)⟩

lemma markD : Fine (v D) {d} {a,x} {b,y} {c} :=
  ⟨dropPair p.t.ax (p.nd x p.t.U p.t.cx.symm),dropPair p.t.by' (p.nd y p.t.W p.t.cy.symm),
    single d (p.lo c p.t.R)⟩

lemma lowPair (h : v A {b,y} ≤ v A {a}) :
    v B {b} < v B {a,x} ∧ v B {b,y} < v B {x} := by
  have t := p.t
  have bad : ¬ Pass (v B) {b,y} {a,x} := by
    intro hh
    exact p.no (pairs4 p.s t
      ⟨own t.ax h,own t.ax (p.ha _ t.ac.symm).2,own t.ax (p.ha _ t.ad.symm).2⟩
      ⟨hh,own t.by' (p.nb.2 _ t.ac.symm),own t.by' (p.nb.2 _ t.ad.symm)⟩ p.markC p.markD)
  exact ⟨lt_of_not_ge (fun g => bad (own t.by' g)),
    lt_of_not_ge (fun g => bad (dropPair t.ax g))⟩

lemma highPair (h : v A {a} ≤ v A {b,y}) :
    v B {a} < v B {b,y} ∧ v B {a,x} < v B {b} ∧ v B {a,x} < v B {y} := by
  have t := p.t
  have bad : ¬ Pass (v B) {a,x} {b,y} := by
    intro hh
    exact p.no (pairs4 p.s.front t
      ⟨hh,own t.ax (p.hb _ t.ac.symm).2,own t.ax (p.hb _ t.ad.symm).2⟩
      ⟨dropFirst t.ax h,.inl ((p.ha _ t.ac.symm).2.trans h),.inl ((p.ha _ t.ad.symm).2.trans h)⟩
      p.markC p.markD)
  exact ⟨lt_of_not_ge (fun g => bad (own t.ax g)),
    lt_of_not_ge (fun g => bad (dropFirst t.by' g)),
    lt_of_not_ge (fun g => bad (dropPair t.by' g))⟩

lemma bothBelow (hx : v A {b,x} ≤ v A {a}) (hy : v A {b,y} ≤ v A {a}) : False := by
  have t := p.t
  have bx := (p.lowPair hy).2.le
  have ay := (p.swap.lowPair hx).1.le
  have cc := cap p.s t p.no (fun z h _ => (p.ha _ h).2) (fun z h _ => (p.hb _ h).1)
    (fun z h _ => p.nc.2 _ h) p.nd hy bx
  have dd : v D {b,y} ≤ v D {d} := by
    apply le_of_not_ge
    intro h
    exact p.no (stealPick p.s.back t.middle (fun z e _ => (p.ha _ e).2) hy
      (p.hb _ t.ac.symm).1 bx (fun z e f => own t.by' (p.bestD z ⟨e,f⟩))
      h ((p.nd x t.U t.cx.symm).trans h) (p.nc.2 d t.ad.symm)
      (p.nc.2 x t.ax.symm) (p.nc.2 y t.ay.symm))
  have cd : Pass (v C) {c} {d} := .inl (p.nc.2 d t.ad.symm)
  have dc : Pass (v D) {d} {c} := single _ (p.lo c t.R)
  have cx : Pass (v C) {c} {x} := .inl (p.nc.2 x t.ax.symm)
  have dx : Pass (v D) {d} {x} := .inl (p.nd x t.U t.cx.symm)
  apply p.no
  rcases le_total (v A ∅) (v A {a,b,y}) with h|h
  · exact finish p.s t cd dc cx dx ⟨cc,dd⟩ (fun z _ _ => dropSingle z h)
      (fun z za _ _ => (p.hb z za).1) (dropTriple t.ab t.ay bx)
  exact finish p.s.front t cd dc cx dx ⟨cc,dd⟩
    (fun z za _ => keepSecond t.ab t.by' ((p.nb.2 z za).trans ay))
    (fun z za _ _ => (p.ha z za).1) (single x h)

lemma boundCX (hy : v A {a} ≤ v A {b,y}) :
    v B {c,x} ≤ v B {a} ∧ v B {c,x} ≤ v B ∅ := by
  have t := p.t
  have q : Six b c a d y x :=
    ⟨t.bc,t.ab.symm,t.bd,t.by',t.bx,t.ac.symm,t.cd,t.cy,t.cx,t.ad,t.ay,t.ax,
      t.dy,t.dx,t.xy.symm⟩
  have bad (e : Fine (v B) {c,x} {b,y} {a} {d}) : False := by
    exact p.no (pairs4 p.s q
      ⟨dropPair t.cx ((p.ha _ t.ax.symm).2.trans hy),.inl hy,
        .inl ((p.ha _ t.ad.symm).2.trans hy)⟩ e
      ⟨dropPair t.by' (p.hc _ t.ay.symm).2,dropPair t.cx (p.hc _ t.ax.symm).2,
        .inl (p.hc _ t.ad.symm).2⟩
      ⟨dropPair t.by' (p.nd y t.W t.cy.symm),dropPair t.cx (p.nd x t.U t.cx.symm),
        single _ p.da⟩)
  constructor
  · exact le_of_not_ge (fun e => bad ⟨dropPair t.by' ((p.hb _ t.ay.symm).2.trans e),
      .inl e,.inl ((p.hb _ t.ad.symm).2.trans e)⟩)
  exact le_of_not_ge (fun e => bad ⟨dropPair t.by' ((p.hb _ t.ay.symm).1.trans e),
    dropSingle _ e,dropSingle _ e⟩)

lemma bothAbove (hy : v A {a} ≤ v A {b,y}) (cc : v C {a,y} ≤ v C {c})
    (ba : v B {a,y} ≤ v B {x}) : False := by
  have t := p.t
  have q : Six a c d b y x :=
    ⟨t.ac,t.ad,t.ab,t.ay,t.ax,t.cd,t.bc.symm,t.cy,t.cx,t.bd.symm,t.dy,t.dx,
      t.by',t.bx,t.xy.symm⟩
  have ax := (p.front.boundCX (p.highPair hy).1.le).1
  have bx := (p.boundCX hy).2
  exact p.no (pairs4 p.s.middle q
    ⟨own t.ay ax,own t.ay (p.ha _ t.ad.symm).2,own t.ay (p.ha _ t.ab.symm).2⟩
    ⟨own t.cx cc,own t.cx (p.nc.2 d t.ad.symm),own t.cx (p.nc.2 b t.ab.symm)⟩
    ⟨single _ (ba.trans (p.hb _ t.ax.symm).1),single _ bx,single _ (p.hb _ t.ab.symm).1⟩
    ⟨dropPair t.ay (p.bestD _ t.W),dropPair t.cx (p.bestD _ t.U),p.hd.pass d⟩)

lemma boundD (cc : v C {a,y} ≤ v C {c}) (aa : v A {a,y} ≤ v A {x})
    (ba : v B {a,y} ≤ v B {x}) : v D {a,d} ≤ v D {b} ∧ v D {a,y} ≤ v D {b} := by
  have t := p.t
  have q : Six a d c x b y :=
    ⟨t.ad,t.ac,t.ax,t.ab,t.ay,t.cd.symm,t.dx,t.bd.symm,t.dy,t.cx,t.bc.symm,t.cy,
      t.bx.symm,t.xy,t.by'⟩
  have s : Four D A C B := ⟨p.s.ad.symm,p.s.cd.symm,p.s.bd.symm,p.s.ac,p.s.ab,p.s.bc.symm⟩
  have bad (u : v D {b} ≤ v D {a,d} ∨ v D {b} ≤ v D {a,y}) : False := by
    have good {g : Item} (f : v D {g} ≤ v D {b}) : Pass (v D) {a,d,y} {g} :=
      u.elim (fun e => keepAB t.ay t.dy (f.trans e)) (fun e => keepSecond t.ad t.dy (f.trans e))
    exact p.no (triple4 s q
      ⟨good le_rfl,good (p.bestD c t.R),good (p.bestD x t.U)⟩
      ⟨through t.ad t.dy (aa.trans (p.na.2 x t.ax.symm)),single _ (p.ha _ t.ac.symm).1,
        single _ (p.ha _ t.ax.symm).1⟩
      ⟨through t.ad t.dy cc,single _ (p.hc _ t.ab.symm).1,.inl (p.nc.2 x t.ax.symm)⟩
      ⟨through t.ad t.dy ba,single _ (p.hb _ t.ab.symm).1,single _ (p.hb _ t.ac.symm).1⟩)
  exact ⟨le_of_not_ge (fun e => bad (.inl e)),le_of_not_ge (fun e => bad (.inr e))⟩

lemma mixed (hy : v A {b,y} ≤ v A {a}) (cc : v C {a,y} ≤ v C {c})
    (aa : v A {a,y} ≤ v A {x}) (ba : v B {a,y} ≤ v B {x}) : False := by
  have t := p.t
  obtain ⟨ad,ay⟩ := p.boundD cc aa ba
  obtain ⟨ax,by0⟩ := p.lowPair hy
  rcases le_total (v A {x}) (v A {d}) with e|e
  · have q : Six a x c b d y :=
      ⟨t.ax,t.ac,t.ab,t.ad,t.ay,t.cx.symm,t.bx.symm,t.dx.symm,t.xy,t.bc.symm,
        t.cd,t.cy,t.bd,t.by',t.dy⟩
    exact p.no (triple4 p.s.front q
      ⟨keepAB t.ay t.xy ((p.nb.2 _ t.ad.symm).trans ax.le),
        keepAB t.ay t.xy ((p.nb.2 _ t.ac.symm).trans ax.le),keepAB t.ay t.xy ax.le⟩
      ⟨through t.ax t.xy (aa.trans e),single _ (p.ha _ t.ac.symm).1,
        single _ (p.ha _ t.ab.symm).1⟩
      ⟨through t.ax t.xy cc,.inl (p.nc.2 _ t.ad.symm),single _ (p.hc _ t.ab.symm).1⟩
      ⟨through t.ax t.xy ay,p.hd.pass d,p.hd.pass c⟩)
  have q := t.middle.exchange.middle
  have s : Four B D C A := p.s.front.back.middle.back
  have by1 := by0.le.trans (p.hb _ t.ax.symm).2
  have ax0 := (p.front.lowPair by1).2.le
  exact p.no (pairs4 s q
    ⟨own t.ad by1,own t.ad (p.hb _ t.ac.symm).2,own t.ad (p.hb _ t.ax.symm).2⟩
    ⟨own t.by' ad,own t.by' (p.bestD _ t.R),own t.by' (p.bestD _ t.U)⟩
    ⟨dropPair t.ad (p.nc.2 _ t.ad.symm),dropPair t.by' (p.nc.2 _ t.ay.symm),
      .inl (p.nc.2 _ t.ax.symm)⟩
    ⟨dropPair t.ad e,.inl ax0,single _ (p.ha _ t.ac.symm).1⟩)

lemma strong (hx : v A {a} ≤ v A {b,x}) : False := by
  obtain ⟨bx,ba,bb⟩ := p.swap.highPair hx
  have aa := (p.front.swap.highPair bx.le).2.2.le
  have cc := cap p.s.front p.t.front p.no (fun z _ g => p.nb.2 z g)
    (fun z _ g => (p.ha _ g).1) (fun z _ g => p.nc.2 _ g) p.nd.flip ba.le aa
  rcases le_total (v A {a}) (v A {b,y}) with hy|hy
  · exact p.bothAbove hy cc bb.le
  exact p.mixed hy cc aa bb.le

lemma impossible : False := by
  rcases le_total (v A {a}) (v A {b,x}) with hx|hx
  · exact p.strong hx
  rcases le_total (v A {a}) (v A {b,y}) with hy|hy
  · exact p.swap.strong hy
  exact p.bothBelow hx hy

end Situation


lemma nextChoice (u : Val) (a : Item) : ∃ c, Next u a c := by
  obtain ⟨c,hc,g⟩ := Ef1SmallPairs.best (n:=4) le_rfl u {a} (by simp)
  exact ⟨c,by simpa using hc,fun z za => g _ (by simp [za])⟩

lemma sharedPair (s : Four A B C D) (hab : a ≠ b)
    (pa : Below (v A) a b) (pb : Below (v B) a b) (pc : Below (v C) a b) : Solution v := by
  apply ef1_four_common_pair (A:=A) (B:=B) (C:=C) (K:=D) ⟨s.ab,s.ac,s.ad,s.bc,s.bd,s.cd⟩ hab
  intro i hi z za zb
  rcases EfRich.allFour s i with e|e|e|e <;> subst i
  · exact pa z ⟨za,zb⟩
  · exact pb z ⟨za,zb⟩
  · exact pc z ⟨za,zb⟩
  exact (hi rfl).elim

lemma belowOf (ha : Apex u a) (na : Next u a b) : Below u a b :=
  fun z hz => ⟨(ha z hz.1).1,(ha z hz.1).2,na.2 z hz.1⟩

lemma twoShare (s : Four A B C D) (hab : a ≠ b) (ha : Apex (v A) a)
    (hb : Apex (v B) a) (hc : Apex (v C) a) (hd : Support (v D) b)
    (lo : ∀ z, Rest a b z → v D {z} ≤ v D ∅) (na : Next (v A) a b)
    (nb : Next (v B) a b) : Solution v := by
  rcases le_total (v D ∅) (v D {a}) with da|da
  · exact sharedPair s.back hab (belowOf ha na) (belowOf hb nb)
      (fun z hz => ⟨lo z hz,(lo z hz).trans da,supportTop hd _ (lo z hz)⟩)
  obtain ⟨c,nc⟩ := nextChoice (v C) a
  by_cases cb : c = b
  · subst c
    exact sharedPair s hab (belowOf ha na) (belowOf hb nb) (belowOf hc nc)
  obtain ⟨d,hd',hm⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v D) {a,b,c}
    (card_le_three.trans (by decide))
  obtain ⟨x,hx⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {d,a,b,c} (card_le_four.trans (by decide))
  obtain ⟨y,hy⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {x,d,a,b,c} card_le_five
  simp only [mem_insert,mem_singleton,not_or] at hd' hx hy
  obtain ⟨eda,edb,edc⟩ := hd'
  obtain ⟨exd,exa,exb,exc⟩ := hx
  obtain ⟨eyx,eyd,eya,eyb,eyc⟩ := hy
  have t : Six a b c d x y :=
    ⟨hab,nc.1.symm,(Ne.symm eda),(Ne.symm exa),(Ne.symm eya),(Ne.symm cb),(Ne.symm edb),(Ne.symm exb),(Ne.symm eyb),
      (Ne.symm edc),(Ne.symm exc),(Ne.symm eyc),(Ne.symm exd),(Ne.symm eyd),(Ne.symm eyx)⟩
  have nd : Pick (v D) a b c d := fun z hz ze => hm _ (by simp [hz.1,hz.2,ze])
  by_contra no
  have p : Situation v A B C D a b c d x y := ⟨s,t,ha,hb,hc,na,nb,nc,hd,da,lo,nd,no⟩
  exact p.impossible

lemma twoAway (s : Four A B C D) (hab : a ≠ b) (ha : Apex (v A) a)
    (hb : Apex (v B) a) (hc : Apex (v C) a) (hd : Support (v D) b)
    (lo : ∀ z, Rest a b z → v D {z} ≤ v D ∅) (nb : ¬ Next (v B) a b)
    (nc : ¬ Next (v C) a b) : Solution v := by
  obtain ⟨f,nf⟩ := nextChoice (v B) a
  obtain ⟨g,ng⟩ := nextChoice (v C) a
  have fb : f ≠ b := by rintro rfl; exact nb nf
  have gb : g ≠ b := by rintro rfl; exact nc ng
  have rd : Room (v D) a f b :=
    Or.imp id (fun h w _ _ => Or.inl (h w)) hd
  have play (z : Item) (za : z ≠ a) (zf : z ≠ f) (zb : z ≠ b)
      (r : Room (v C) a f z) : Solution v :=
    ef1_four_repeated_favorite s ⟨nf.1.symm,za.symm,hab,zf.symm,fb,zb⟩
      (fun w wa _ => ha w wa) (fun w wa _ => hb w wa) nf.2 r rd
      (.inl ⟨.inr (hc _ nf.1).1,.inr (lo f ⟨nf.1,fb⟩)⟩)
  by_cases gf : g = f
  · subst g
    obtain ⟨z,hz⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {a,f,b} (card_le_three.trans (by decide))
    simp only [mem_insert,mem_singleton,not_or] at hz
    exact play z hz.1 hz.2.1 hz.2.2
      (.inr fun w wa _ => .inr ⟨(hc w wa).1,(hc w wa).2,ng.2 w wa⟩)
  exact play g ng.1 gf gb (.inr fun w wa _ => .inl (ng.2 w wa))

end EfTriple

open EfTriple EfRich EfRepeat Ef1SmallPairs in
theorem ef1_four_three_sole {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C D : Fin 4} {a b : Fin (4+2)}
    (s : Four A B C D) (hab : a ≠ b)
    (ha : Apex (v A) a) (hb : Apex (v B) a) (hc : Apex (v C) a)
    (hd : Support (v D) b) (lo : ∀ z, Rest a b z → v D {z} ≤ v D ∅) : Solution v := by
  by_cases na : Next (v A) a b
  · by_cases nb : Next (v B) a b
    · exact twoShare s hab ha hb hc hd lo na nb
    by_cases nc : Next (v C) a b
    · exact twoShare s.middle hab ha hc hb hd lo na nc
    exact twoAway s hab ha hb hc hd lo nb nc
  by_cases nb : Next (v B) a b
  · by_cases nc : Next (v C) a b
    · exact twoShare s.cycle hab hb hc ha hd lo nb nc
    exact twoAway s.front hab hb ha hc hd lo na nc
  exact twoAway s.third hab hc ha hb hd lo na nb

namespace EfTwo
open Finset Ef1SmallPairs EfRepeat EfRich

variable {v : Profile} {A B C D : Agent} {a b : Item} {P Q : Agent → Prop} {u : Val}

def Many (P : Agent → Prop) := ∀ i, ∃ j, j ≠ i ∧ P j

def Split (P Q : Agent → Prop) :=
  ∃ A B C D, Four A B C D ∧ P A ∧ Q B ∧ P C ∧ Q D

lemma exchange (s : Four A B C D) (pa : P A) (pb : P B) (pc : P C)
    (nb : ¬ Q B) (qd : Q D) (m : Many Q) : Split P Q := by
  obtain ⟨i,ne,q⟩ := m D
  rcases allFour s i with e|e|e|e <;> subst i
  · exact ⟨_,_,_,_,s.front,pb,q,pc,qd⟩
  · exact (nb q).elim
  · exact ⟨_,_,_,_,s.middle,pa,q,pb,qd⟩
  exact (ne rfl).elim

lemma forced (s : Four A B C D) (nb : ¬ Q B) (nd : ¬ Q D) (m : Many Q) : Q A := by
  obtain ⟨i,ne,q⟩ := m C
  rcases allFour s i with e|e|e|e <;> subst i
  · exact q
  · exact (nb q).elim
  · exact (ne rfl).elim
  exact (nd q).elim

lemma partition (p : Many P) (q : Many Q) (full : ∀ i, P i ∨ Q i) : Split P Q := by
  obtain ⟨A,_,pa⟩ := p 0
  obtain ⟨C,ca,pc⟩ := p A
  obtain ⟨B,D,s⟩ := (show ∀ a c : Agent, a ≠ c → ∃ b d, Four a b c d from by
    intro a c e
    obtain ⟨b,d,h⟩ := (show ∀ i k : Fin 4, i ≠ k →
        ∃ j l, i ≠ j ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l by decide +kernel) a c e
    exact ⟨b,d,h.1,e,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩) A C ca.symm
  by_cases b : Q B
  · by_cases d : Q D
    · exact ⟨_,_,_,_,s,pa,b,pc,d⟩
    exact exchange s.middle.back.middle pa ((full D).resolve_right d) pc d b q
  have pb := (full B).resolve_right b
  by_cases d : Q D
  · exact exchange s pa pb pc b d q
  have pd := (full D).resolve_right d
  have t : Four C B A D := s.middle.front.middle
  exact ⟨_,_,_,_,s.front.back,pb,forced s b d q,pd,forced t b d q⟩

lemma mark (h : Limited u a b) (e : Eligible u a) : Wing u a b := by
  intro z za zb
  have w := blocked h z ⟨za,zb⟩
  exact ⟨w,e.elim (fun p => w.trans p) (fun p => p _)⟩

lemma has (h : Limited u a b) : Eligible u a ∨ Eligible u b := by
  obtain ⟨x,t⟩ := EfRich.top u
  by_cases e : x = a
  · subst x
    exact .inl (.inr t)
  by_cases d : x = b
  · subst x
    exact .inr (.inr t)
  exact (h x ⟨e,d⟩ (.inr t)).elim

lemma apex (h : Limited u a b) (n : ¬Eligible u b) : Apex u a := by
  have ea := (has h).resolve_right n
  intro z za
  have nz : ¬Eligible u z := by
    by_cases e : z = b
    · subst z
      exact n
    exact h z ⟨za,e⟩
  have le : u {z} ≤ u ∅ := le_of_not_ge (fun q => nz (.inl q))
  exact ⟨le,ea.elim (fun q => le.trans q) (fun q => q z)⟩

lemma sole (ab : a ≠ b) (h : ∀ i, Limited (v i) a b) (p : ∃ i, Eligible (v i) b)
    (n : ¬ Many (fun i => Eligible (v i) b)) : Solution v := by
  obtain ⟨D,d⟩ := p
  have lone (i) (e : i ≠ D) : Apex (v i) a := by
    apply apex (h i)
    intro q
    apply n
    intro j
    by_cases g : D = j
    · subst j
      exact ⟨i,e,q⟩
    exact ⟨D,g,d⟩
  obtain ⟨A,B,C,t⟩ := (show ∀ l : Fin 4, ∃ i j k,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l by decide +kernel) D
  have s : Four A B C D := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2⟩
  exact ef1_four_three_sole s ab (lone A s.ad) (lone B s.bd) (lone C s.cd) d (blocked (h D))

lemma joint (ab : a ≠ b) (h : ∀ i, Limited (v i) a b)
    (p : Many (fun i => Eligible (v i) a)) (q : Many (fun i => Eligible (v i) b))
    (hS : ∀ i x y, x ≠ y → v i {x} ≠ v i {y}) : Solution v := by
  obtain ⟨A,B,C,D,s,pa,qb,pc,qd⟩ := partition p q (fun i => has (h i))
  have ha := mark (h A) pa
  have hb := mark (limitedFlip (h B)) qb
  have hc := mark (h C) pc
  have hd := mark (limitedFlip (h D)) qd
  by_cases low : ∀ i, ∃ x, Rest a b x ∧ v i {a,b} ≤ v i {x}
  · exact ef1_four_low_joint s ab ha hb hc hd low
  apply ef1_four_high_joint s ab ha hb hc hd hS
  obtain ⟨i,g⟩ := not_forall.mp low
  exact ⟨i,fun x hx => le_of_not_ge (fun e => g ⟨x,hx,e⟩)⟩

end EfTwo

open EfRich Ef1SmallPairs in
theorem ef1_four_two_eligible (v : Fin 4 → Finset (Fin 6) → ℝ) (H : Finset (Fin 6))
    (hH : H.card = 2) (hE : ∀ x, x ∈ H ↔ ∃ i, Eligible (v i) x)
    (hS : ∀ i x y, x ≠ y → v i {x} ≠ v i {y})
    (h0 : ∀ i x, v i {x} ≠ v i ∅) : Solution v := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp hH
  have h (i) : Limited (v i) a b := by
    intro z hz g
    have m := (hE z).mpr ⟨i,g⟩
    rw [e,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim hz.1 hz.2
  by_cases p : EfTwo.Many (fun i => Eligible (v i) a)
  · by_cases q : EfTwo.Many (fun i => Eligible (v i) b)
    · exact EfTwo.joint ab h p q hS
    exact EfTwo.sole ab h ((hE b).mp (by rw [e]; simp)) q
  exact EfTwo.sole ab.symm (fun i => limitedFlip (h i)) ((hE a).mp (by rw [e]; simp)) p

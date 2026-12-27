import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_repeated_favorite

Topic: fair_division   Node: ead7a12e95fb

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

For four agents and six items, single out two items a,b. Suppose A and B each value each residual singleton weakly below empty and a. For B each is also weakly below b. Give C,D two distinct residual singleton marks. For each owner either its mark is worth at least empty, or each residual singleton strictly above its mark lies weakly below empty, a and b. Suppose one of a,b is weakly below empty for each of C,D whose mark is strictly below empty, with the same choice for those agents. Then a complete EF1 allocation exists with one deletion total per comparison.
-/

namespace EfRepeat

open Finset Ef1SmallPairs
abbrev Agent := Fin 4
abbrev Item := Fin (4+2)
abbrev Bag := Finset Item
abbrev Val := Bag → ℝ
abbrev Profile := Agent → Val

structure Four (A B C D : Agent) : Prop where
  ab : A ≠ B
  ac : A ≠ C
  ad : A ≠ D
  bc : B ≠ C
  bd : B ≠ D
  cd : C ≠ D

structure Six (a b c d x y : Item) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ax : a ≠ x
  ay : a ≠ y
  bc : b ≠ c
  bd : b ≠ d
  bx : b ≠ x
  by' : b ≠ y
  cd : c ≠ d
  cx : c ≠ x
  cy : c ≠ y
  dx : d ≠ x
  dy : d ≠ y
  xy : x ≠ y

variable {A B C D : Agent} {a b c d x y : Item} {u w : Val} {v : Profile}

lemma Four.front (s : Four A B C D) : Four B A C D :=
  ⟨s.ab.symm, s.bc, s.bd, s.ac, s.ad, s.cd⟩

lemma Four.back (s : Four A B C D) : Four A B D C :=
  ⟨s.ab, s.ad, s.ac, s.bd, s.bc, s.cd.symm⟩

lemma Four.middle (s : Four A B C D) : Four A C B D :=
  ⟨s.ac, s.ab, s.ad, s.bc.symm, s.cd, s.bd⟩

lemma Six.front (t : Six a b c d x y) : Six b a c d x y :=
  ⟨t.ab.symm,t.bc,t.bd,t.bx,t.by',t.ac,t.ad,t.ax,t.ay,t.cd,t.cx,t.cy,t.dx,t.dy,t.xy⟩

lemma Six.middle (t : Six a b c d x y) : Six a b d c x y :=
  ⟨t.ab,t.ad,t.ac,t.ax,t.ay,t.bd,t.bc,t.bx,t.by',t.cd.symm,t.dx,t.dy,t.cx,t.cy,t.xy⟩

lemma Six.back (t : Six a b c d x y) : Six a b c d y x :=
  ⟨t.ab,t.ac,t.ad,t.ay,t.ax,t.bc,t.bd,t.by',t.bx,t.cd,t.cy,t.cx,t.dy,t.dx,t.xy.symm⟩

lemma Six.exchange (t : Six a b c d x y) : Six a b x d c y :=
  ⟨t.ab,t.ax,t.ad,t.ac,t.ay,t.bx,t.bd,t.bc,t.by',t.dx.symm,t.cx.symm,t.xy,t.cd.symm,t.dy,t.cy⟩

lemma Six.rotate (t : Six a b c d x y) : Six x a c d b y :=
  ⟨t.ax.symm,t.cx.symm,t.dx.symm,t.bx.symm,t.xy,t.ac,t.ad,t.ab,t.ay,t.cd,t.bc.symm,
   t.cy,t.bd.symm,t.dy,t.by'⟩

lemma Six.all (t : Six a b c d x y) (z : Item) :
    z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = x ∨ z = y := by
  have h : ({a,b,c,d,x,y} : Bag) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [t.ab,t.ac,t.ad,t.ax,t.ay,t.bc,t.bd,t.bx,t.by',t.cd,t.cx,t.cy,t.dx,t.dy,t.xy,
      Item]
  have hz : z ∈ ({a,b,c,d,x,y} : Bag) := by rw [h]; exact mem_univ _
  simpa using hz

def Fine (u : Val) (P Q R S : Bag) : Prop :=
  Pass u P Q ∧ Pass u P R ∧ Pass u P S

def Exclusive (P Q R S : Bag) : Prop :=
  ∀ z, (z ∈ P ∧ z ∉ Q ∧ z ∉ R ∧ z ∉ S) ∨
       (z ∉ P ∧ z ∈ Q ∧ z ∉ R ∧ z ∉ S) ∨
       (z ∉ P ∧ z ∉ Q ∧ z ∈ R ∧ z ∉ S) ∨
       (z ∉ P ∧ z ∉ Q ∧ z ∉ R ∧ z ∈ S)

lemma give {P Q R S : Bag} (s : Four A B C D) (h : Exclusive P Q R S)
    (ha : Fine (v A) P Q R S) (hb : Fine (v B) Q P R S)
    (hc : Fine (v C) R P Q S) (hd : Fine (v D) S P Q R) : Solution v := by
  let X (i : Agent) := if i = A then P else if i = B then Q else if i = C then R else S
  have xa : X A = P := by simp [X]
  have xb : X B = Q := by simp [X,s.ab.symm]
  have xc : X C = R := by simp [X,s.ac.symm,s.bc.symm]
  have xd : X D = S := by simp [X,s.ad.symm,s.bd.symm,s.cd.symm]
  have cover (i : Agent) : i = A ∨ i = B ∨ i = C ∨ i = D := by
    have e : ({A,B,C,D} : Finset Agent) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [s.ab,s.ac,s.ad,s.bc,s.bd,s.cd,Agent]
    have hi : i ∈ ({A,B,C,D} : Finset Agent) := by rw [e]; exact mem_univ _
    simpa using hi
  apply realize X
  · intro z
    rcases h z with ⟨hp,hq,hr,hs⟩|⟨hp,hq,hr,hs⟩|⟨hp,hq,hr,hs⟩|⟨hp,hq,hr,hs⟩
    · refine ⟨A, by dsimp only; rwa [xa], fun i hi => ?_⟩
      rcases cover i with rfl|rfl|rfl|rfl
      · rfl
      · exact (hq (xb ▸ hi)).elim
      · exact (hr (xc ▸ hi)).elim
      · exact (hs (xd ▸ hi)).elim
    · refine ⟨B, by dsimp only; rwa [xb], fun i hi => ?_⟩
      rcases cover i with rfl|rfl|rfl|rfl
      · exact (hp (xa ▸ hi)).elim
      · rfl
      · exact (hr (xc ▸ hi)).elim
      · exact (hs (xd ▸ hi)).elim
    · refine ⟨C, by dsimp only; rwa [xc], fun i hi => ?_⟩
      rcases cover i with rfl|rfl|rfl|rfl
      · exact (hp (xa ▸ hi)).elim
      · exact (hq (xb ▸ hi)).elim
      · rfl
      · exact (hs (xd ▸ hi)).elim
    · refine ⟨D, by dsimp only; rwa [xd], fun i hi => ?_⟩
      rcases cover i with rfl|rfl|rfl|rfl
      · exact (hp (xa ▸ hi)).elim
      · exact (hq (xb ▸ hi)).elim
      · exact (hr (xc ▸ hi)).elim
      · rfl
  intro i j
  rcases cover i with rfl|rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl|rfl <;>
    simp only [xa,xb,xc,xd] <;>
    first | exact Or.inl le_rfl | exact ha.1 | exact ha.2.1 | exact ha.2.2
          | exact hb.1 | exact hb.2.1 | exact hb.2.2 | exact hc.1 | exact hc.2.1
          | exact hc.2.2 | exact hd.1 | exact hd.2.1 | exact hd.2.2

lemma pairs4 (s : Four A B C D) (t : Six a b c d x y)
    (ha : Fine (v A) {a,x} {b,y} {c} {d})
    (hb : Fine (v B) {b,y} {a,x} {c} {d})
    (hc : Fine (v C) {c} {a,x} {b,y} {d})
    (hd : Fine (v D) {d} {a,x} {b,y} {c}) : Solution v := by
  apply give s _ ha hb hc hd
  intro z
  rcases t.all z with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [t.ab,t.ac,t.ad,t.ax,t.ay,t.bc,t.bd,t.bx,t.by',t.cd,t.cx,t.cy,t.dx,t.dy,t.xy,
      t.ab.symm,t.ac.symm,t.ad.symm,t.ax.symm,t.ay.symm,t.bc.symm,t.bd.symm,t.bx.symm,
      t.by'.symm,t.cd.symm,t.cx.symm,t.cy.symm,t.dx.symm,t.dy.symm,t.xy.symm]

lemma triple4 (s : Four A B C D) (t : Six a b c d x y)
    (ha : Fine (v A) {a,b,y} {x} {c} {d})
    (hb : Fine (v B) {x} {a,b,y} {c} {d})
    (hc : Fine (v C) {c} {a,b,y} {x} {d})
    (hd : Fine (v D) {d} {a,b,y} {x} {c}) : Solution v := by
  apply give s _ ha hb hc hd
  intro z
  rcases t.all z with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [t.ab,t.ac,t.ad,t.ax,t.ay,t.bc,t.bd,t.bx,t.by',t.cd,t.cx,t.cy,t.dx,t.dy,t.xy,
      t.ab.symm,t.ac.symm,t.ad.symm,t.ax.symm,t.ay.symm,t.bc.symm,t.bd.symm,t.bx.symm,
      t.by'.symm,t.cd.symm,t.cx.symm,t.cy.symm,t.dx.symm,t.dy.symm,t.xy.symm]

def Support (u : Val) (a : Item) : Prop := u ∅ ≤ u {a} ∨ ∀ z, u {z} ≤ u {a}

lemma Support.up (ha : Support u a) (h : u {a} ≤ u {b}) : Support u b :=
  Or.imp (fun g => g.trans h) (fun g z => (g z).trans h) ha

lemma dropSingle {P : Bag} (z : Item) (h : u ∅ ≤ u P) : Pass u P {z} :=
  Or.inr (Or.inr ⟨z, by simp, by simpa using h⟩)

lemma Support.pass (ha : Support u a) (z : Item) : Pass u {a} {z} :=
  Or.elim ha (dropSingle z) (fun g => Or.inl (g z))

lemma own {P : Bag} (e : a ≠ x) (h : u P ≤ u {a}) : Pass u {a,x} P :=
  Or.inr (Or.inl ⟨x,by simp,by rw [erase_insert_of_ne e]; simpa using h⟩)

lemma dropPair {P : Bag} (e : a ≠ x) (h : u {x} ≤ u P) : Pass u P {a,x} :=
  Or.inr (Or.inr ⟨a,by simp,by simpa [e] using h⟩)

lemma dropFirst {P : Bag} (e : a ≠ x) (h : u {a} ≤ u P) : Pass u P {a,x} :=
  Or.inr (Or.inr ⟨x,by simp,by rw [erase_insert_of_ne e]; simpa using h⟩)

lemma dropTriple {P : Bag} (e : a ≠ b) (f : a ≠ y) (h : u {b,y} ≤ u P) :
    Pass u P {a,b,y} :=
  Or.inr (Or.inr ⟨a,by simp,by simpa [e,f] using h⟩)

lemma keepTriple {P : Bag} (e : a ≠ b) (f : a ≠ y) (h : u P ≤ u {b,y}) :
    Pass u {a,b,y} P :=
  Or.inr (Or.inl ⟨a,by simp,by simpa [e,f] using h⟩)

lemma keepSecond {P : Bag} (e : a ≠ b) (f : b ≠ y) (h : u P ≤ u {a,y}) :
    Pass u {a,b,y} P :=
  Or.inr (Or.inl ⟨b,by simp,by rw [erase_insert_of_ne e]; simpa [f] using h⟩)

def Enough (u : Val) (a b c d : Item) : Prop :=
  u ∅ ≤ u {c} ∨ u {d} ≤ u {c} ∨ (u {d} ≤ u ∅ ∧ u {d} ≤ u {a} ∧ u {d} ≤ u {b})

lemma Enough.pass (hc : Enough u a b c d) : Pass u {c} {d} := by
  rcases hc with e|e|e
  · exact dropSingle _ e
  · exact .inl e
  exact single _ e.1

lemma Enough.rev (hc : Enough u a b c d) : Enough u b a c d :=
  Or.imp id (Or.imp id (fun t => ⟨t.1,t.2.2,t.2.1⟩)) hc

def Room (u : Val) (a b c : Item) : Prop :=
  u ∅ ≤ u {c} ∨ ∀ z, z ≠ a → z ≠ b →
    u {z} ≤ u {c} ∨ (u {z} ≤ u ∅ ∧ u {z} ≤ u {a} ∧ u {z} ≤ u {b})

lemma Room.up (h : Room u a b c) (e : u {c} ≤ u {d}) : Room u a b d :=
  Or.imp (fun f => f.trans e) (fun f z ha hb => (f z ha hb).imp_left (fun g => g.trans e)) h

lemma Room.rev (h : Room u a b c) : Room u b a c :=
  Or.imp id (fun f z hb ha => (f z ha hb).imp_right (fun t => ⟨t.1,t.2.2,t.2.1⟩)) h

lemma Room.wins (h : Room u a b c) (da : d ≠ a) (db : d ≠ b) : Enough u a b c d :=
  Or.imp id (fun f => f d da db) h

structure Marks (u w : Val) (a b c d x y : Item) : Prop where
  left : Enough u a b c d
  right : Enough w a b d c
  cx : u {x} ≤ u {c}
  cy : u {y} ≤ u {c}
  dx : w {x} ≤ w {d}
  dy : w {y} ≤ w {d}
  prefs : u {d} ≤ u {c} ∨ w {c} ≤ w {d}

lemma Marks.flip (m : Marks u w a b c d x y) : Marks w u a b d c x y :=
  ⟨m.right,m.left,m.dx,m.dy,m.cx,m.cy,m.prefs.symm⟩

lemma Marks.swap (m : Marks u w a b c d x y) : Marks u w a b c d y x :=
  ⟨m.left,m.right,m.cy,m.cx,m.dy,m.dx,m.prefs⟩

lemma Marks.rev (m : Marks u w a b c d x y) : Marks u w b a c d x y :=
  ⟨m.left.rev,m.right.rev,m.cx,m.cy,m.dx,m.dy,m.prefs⟩

lemma Marks.first (m : Marks u w a b c d x y) (t : Six a b c d x y) :
    Fine u {c} {a,x} {b,y} {d} :=
  ⟨dropPair t.ax m.cx, dropPair t.by' m.cy, m.left.pass⟩

lemma Marks.second (m : Marks u w a b c d x y) (t : Six a b c d x y) :
    Fine w {d} {a,x} {b,y} {c} :=
  m.flip.first t.middle

lemma chooseMarks (ht : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hc : Room u a b c) (hd : Room w a b d) :
    ∃ r z x y, Six a b r z x y ∧ Marks u w a b r z x y ∧ u {c} ≤ u {r} ∧ w {d} ≤ w {z} := by
  obtain ⟨eab,eac,ead,ebc,ebd,ecd⟩ := ht
  let L : Finset (Item × Item) := univ.filter fun (p : Item × Item) =>
    a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧ p.1 ≠ p.2 ∧
    u {c} ≤ u {p.1} ∧ w {d} ≤ w {p.2}
  have hL : L.Nonempty := ⟨(c,d),mem_filter.mpr
    ⟨mem_univ _,eac,ead,ebc,ebd,ecd,le_rfl,le_rfl⟩⟩
  obtain ⟨⟨r,z⟩,hm,hmax⟩ := exists_max_image L (fun p => u {p.1} + w {p.2}) hL
  obtain ⟨ear,eaz,ebr,ebz,erz,hcr,hdz⟩ := (mem_filter.mp hm).2
  change u {c} ≤ u {r} at hcr
  change w {d} ≤ w {z} at hdz
  change a ≠ r at ear
  change a ≠ z at eaz
  change b ≠ r at ebr
  change b ≠ z at ebz
  change r ≠ z at erz
  have mx (p q : Item) (ep : a ≠ p) (eq : a ≠ q) (fp : b ≠ p) (fq : b ≠ q)
      (ne : p ≠ q) (hp : u {c} ≤ u {p}) (hq : w {d} ≤ w {q}) :
      u {p} + w {q} ≤ u {r} + w {z} :=
    hmax (p,q) (mem_filter.mpr ⟨mem_univ _,ep,eq,fp,fq,ne,hp,hq⟩)
  obtain ⟨x,hx⟩ := fresh (n:=4) le_rfl {a,b,r,z} (by simp [eab,ear,eaz,ebr,ebz,erz])
  obtain ⟨y,hy⟩ := fresh (n:=4) le_rfl {x,a,b,r,z} (by
    have hk := card_insert_le x ({a,b,r,z} : Bag)
    simpa [eab,ear,eaz,ebr,ebz,erz] using hk)
  simp only [mem_insert,mem_singleton,not_or] at hx hy
  obtain ⟨exa,exb,exr,exz⟩ := hx
  obtain ⟨eyx,eya,eyb,eyr,eyz⟩ := hy
  have up (p : Item) (pa : p ≠ a) (pb : p ≠ b) (pz : p ≠ z) : u {p} ≤ u {r} := by
    by_contra! h
    have hk := mx p z pa.symm eaz pb.symm ebz pz (hcr.trans h.le) hdz
    linarith only [hk,h]
  have down (q : Item) (qa : q ≠ a) (qb : q ≠ b) (qr : q ≠ r) : w {q} ≤ w {z} := by
    by_contra! h
    have hk := mx r q ear qa.symm ebr qb.symm qr.symm hcr (hdz.trans h.le)
    linarith only [hk,h]
  refine ⟨r,z,x,y,⟨eab,ear,eaz,(Ne.symm exa),(Ne.symm eya),ebr,ebz,(Ne.symm exb),(Ne.symm eyb),erz,
    (Ne.symm exr),(Ne.symm eyr),(Ne.symm exz),(Ne.symm eyz),(Ne.symm eyx)⟩,⟨(hc.up hcr).wins (Ne.symm eaz) (Ne.symm ebz),(hd.up hdz).wins (Ne.symm ear) (Ne.symm ebr),
    up x exa exb exz,up y eya eyb eyz,down x exa exb exr,down y eya eyb eyr,?_⟩,hcr,hdz⟩
  by_contra! h
  have hk := mx z r eaz ear ebz ebr erz.symm (hcr.trans h.1.le) (hdz.trans h.2.le)
  linarith only [hk,h.1,h.2]


def Wing (u : Val) (a b : Item) : Prop :=
  ∀ z, z ≠ a → z ≠ b → u {z} ≤ u ∅ ∧ u {z} ≤ u {a}

lemma low (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y) (hno : ¬ Solution v)
    (ha : Wing (v A) a b) (hb : ∀ z, z ≠ a → v B {z} ≤ v B {b})
    (h : v A {b,y} ≤ v A {a}) :
    v B {b} < v B {a,x} ∧ v B {b,y} < v B {x} := by
  have bad : ¬ Pass (v B) {b,y} {a,x} := by
    intro hh
    apply hno
    exact pairs4 s t
      ⟨own t.ax h,own t.ax ((ha c t.ac.symm t.bc.symm).2),own t.ax ((ha d t.ad.symm t.bd.symm).2)⟩
      ⟨hh,own t.by' (hb c t.ac.symm),own t.by' (hb d t.ad.symm)⟩
      (m.first t) (m.second t)
  exact ⟨lt_of_not_ge (fun g => bad (own t.by' g)),
    lt_of_not_ge (fun g => bad (dropPair t.ax g))⟩

lemma high (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y) (hno : ¬ Solution v)
    (ha : Wing (v A) a b) (hb : Wing (v B) a b)
    (h : v A {a} ≤ v A {b,y}) :
    v B {a} < v B {b,y} ∧ v B {a,x} < v B {b} ∧ v B {a,x} < v B {y} := by
  have bad : ¬ Pass (v B) {a,x} {b,y} := by
    intro hh
    apply hno
    exact pairs4 s.front t
      ⟨hh,own t.ax ((hb c t.ac.symm t.bc.symm).2),own t.ax ((hb d t.ad.symm t.bd.symm).2)⟩
      ⟨dropFirst t.ax h,Or.inl (((ha c t.ac.symm t.bc.symm).2).trans h),
        Or.inl (((ha d t.ad.symm t.bd.symm).2).trans h)⟩
      (m.first t) (m.second t)
  exact ⟨lt_of_not_ge (fun g => bad (own t.ax g)),
    lt_of_not_ge (fun g => bad (dropFirst t.by' g)),
    lt_of_not_ge (fun g => bad (dropPair t.by' g))⟩

lemma stealMove (s : Four A B C D) (t : Six a b c d x y)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (ha0 : v A {b,y} ≤ v A {a})
    (hbd : v B {d} ≤ v B ∅)
    (hbc : v B {b,y} ≤ v B {c}) (hbx : v B {x} ≤ v B {c})
    (hc : ∀ z, z ≠ a → z ≠ b → Pass (v C) {b,y} {z})
    (hcx : v C {x} ≤ v C {b,y})
    (hd : v D {c} ≤ v D {d}) (hdx : v D {x} ≤ v D {d}) (hdy : v D {y} ≤ v D {d}) :
    Solution v :=
  pairs4 s.middle t
    ⟨own t.ax ha0,own t.ax (ha c t.ac.symm t.bc.symm),own t.ax (ha d t.ad.symm t.bd.symm)⟩
    ⟨dropPair t.ax hcx,hc c t.ac.symm t.bc.symm,hc d t.ad.symm t.bd.symm⟩
    ⟨dropPair t.ax hbx,Or.inl hbc,single c hbd⟩
    ⟨dropPair t.ax hdx,dropPair t.by' hdy,Or.inl hd⟩

lemma stealPick (s : Four A B C D) (t : Six a b c d x y)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (ha0 : v A {b,y} ≤ v A {a})
    (hbd : v B {d} ≤ v B ∅) (hb0 : v B {b,y} ≤ v B {x})
    (hc : ∀ z, z ≠ a → z ≠ b → Pass (v C) {b,y} {z})
    (hcc : v C {c} ≤ v C {b,y}) (hcx : v C {x} ≤ v C {b,y})
    (hdc : v D {c} ≤ v D {d})
    (hdx : v D {x} ≤ v D {d}) (hdy : v D {y} ≤ v D {d}) : Solution v := by
  rcases le_total (v B {x}) (v B {c}) with h|h
  · exact stealMove s t ha ha0 hbd (hb0.trans h) h hc hcx hdc hdx hdy
  exact stealMove s t.exchange ha ha0 hbd hb0 h hc hcc hdx hdc hdy

lemma steal (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (ha0 : v A {b,y} ≤ v A {a})
    (hb : ∀ z, z ≠ a → z ≠ b → v B {z} ≤ v B ∅)
    (hb0 : v B {b,y} ≤ v B {x})
    (hc : v C {c} ≤ v C {b,y}) : Solution v := by
  have hcc (z) (za : z ≠ a) (zb : z ≠ b) : Pass (v C) {b,y} {z} := by
    rcases t.all z with w|w|w|w|w|w <;> subst z
    · exact (za rfl).elim
    · exact (zb rfl).elim
    · exact .inl hc
    · rcases m.left with e|e|e
      · exact dropSingle _ (e.trans hc)
      · exact .inl (e.trans hc)
      exact own t.by' e.2.2
    · exact .inl (m.cx.trans hc)
    exact .inl (m.cy.trans hc)
  have hcx := m.cx.trans hc
  by_cases h : v D {c} ≤ v D {d}
  · exact stealPick s t ha ha0 (hb d t.ad.symm t.bd.symm) hb0 hcc hc hcx
      h m.dx m.dy
  have h' : v D {d} ≤ v D {c} := (lt_of_not_ge h).le
  exact stealPick s t.middle ha ha0 (hb c t.ac.symm t.bc.symm) hb0 hcc
    ((m.prefs.resolve_right h).trans hc) hcx h' (m.dx.trans h') (m.dy.trans h')

lemma forceMarks (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y) (hno : ¬ Solution v)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (ha0 : v A {b,y} ≤ v A {a})
    (hb : ∀ z, z ≠ a → z ≠ b → v B {z} ≤ v B ∅)
    (hb0 : v B {b,y} ≤ v B {x}) :
    v C {b,y} ≤ v C {c} ∧ v D {b,y} ≤ v D {d} :=
  ⟨le_of_not_ge (fun h => hno (steal s t m ha ha0 hb hb0 h)),
   le_of_not_ge (fun h => hno (steal s.back t.middle m.flip ha ha0 hb hb0 h))⟩

lemma keepLast {P : Bag} (e : a ≠ y) (f : b ≠ y) (h : u P ≤ u {b,a}) :
    Pass u {a,b,y} P :=
  Or.inr (Or.inl ⟨y,by simp,by
    rw [erase_insert_of_ne e,erase_insert_of_ne f]
    rw [Finset.pair_comm b a] at h
    simpa using h⟩)

lemma finish (s : Four A B C D) (t : Six a b c d x y)
    (hc : Pass (v C) {c} {d}) (hd : Pass (v D) {d} {c})
    (cx : Pass (v C) {c} {x}) (dx : Pass (v D) {d} {x})
    (hm : v C {b,y} ≤ v C {c} ∧ v D {b,y} ≤ v D {d})
    (ha : ∀ z, z ≠ a → z ≠ b → Pass (v A) {a,b,y} {z})
    (hb : ∀ z, z ≠ a → z ≠ b → z ≠ x → v B {z} ≤ v B ∅)
    (hp : Pass (v B) {x} {a,b,y}) : Solution v :=
  triple4 s t
    ⟨ha x t.ax.symm t.bx.symm,ha c t.ac.symm t.bc.symm,ha d t.ad.symm t.bd.symm⟩
    ⟨hp,single x (hb c t.ac.symm t.bc.symm t.cx),single x (hb d t.ad.symm t.bd.symm t.dx)⟩
    ⟨dropTriple t.ab t.ay hm.1,cx,hc⟩
    ⟨dropTriple t.ab t.ay hm.2,dx,hd⟩


lemma bothLow (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y) (hno : ¬ Solution v)
    (ha : Wing (v A) a b) (hb : Wing (v B) a b)
    (hm : ∀ z, z ≠ a → v B {z} ≤ v B {b})
    (hx : v A {b,x} ≤ v A {a}) (hy : v A {b,y} ≤ v A {a}) : Solution v := by
  have hby := (low s t m hno ha hm hy).2
  have hay := (low s t.back m.swap hno ha hm hx).1
  have marks := forceMarks s t m hno (fun z h g => (ha z h g).2) hy
    (fun z h g => (hb z h g).1) hby.le
  rcases le_total (v A ∅) (v A {a,b,y}) with h|h
  · exact finish s t m.left.pass m.right.pass (.inl m.cx) (.inl m.dx) marks
      (fun z _ _ => dropSingle z h) (fun z h' g _ => (hb z h' g).1) (dropTriple t.ab t.ay hby.le)
  exact finish s.front t m.left.pass m.right.pass (.inl m.cx) (.inl m.dx) marks
    (fun z h' _ => keepSecond t.ab t.by' ((hm z h').trans hay.le))
    (fun z h' g _ => (ha z h' g).1) (single x h)

def Cover (u w : Val) (a b c d : Item) :=
  (Pass u {c} {b} ∧ Pass w {d} {b}) ∨ (Pass u {c} {a} ∧ Pass w {d} {a})

lemma oneHigh (s : Four A B C D) (t : Six a b c d x y)
    (m : Marks (v C) (v D) a b c d x y) (hno : ¬ Solution v)
    (ha : Wing (v A) a b) (hb : Wing (v B) a b)
    (hm : ∀ z, z ≠ a → v B {z} ≤ v B {b})
    (cover : Cover (v C) (v D) a b c d)
    (hx : v A {a} ≤ v A {b,x}) : Solution v := by
  have hB := high s t.back m.swap hno ha hb hx
  have hA := high s.front t.back m.swap hno hb ha hB.1.le
  have marks := forceMarks s.front t.front m.rev hno (fun z _ h => hm z h) hB.2.1.le
    (fun z g h => (ha z h g).1) hA.2.2.le
  rcases le_total (v A {a}) (v A {b,y}) with h|h
  · exact finish s t.front m.left.pass m.right.pass (.inl m.cx) (.inl m.dx) marks
      (fun z g hz => keepSecond t.ab.symm t.ay ((ha z hz g).2.trans h))
      (fun z g hz _ => (hb z hz g).1)
      (dropTriple t.ab.symm t.by' hB.2.2.le)
  obtain ⟨hax,hby⟩ := low s t m hno ha hm h
  rcases cover with u|u
  · exact finish s.front t.rotate m.left.pass m.right.pass u.1 u.2 marks
      (fun z _ hz => keepLast t.xy t.ay ((hm z hz).trans hax.le))
      (fun z _ hz g => (ha z hz g).1)
      (dropTriple t.ax.symm t.xy hA.2.1.le)
  have marks' := forceMarks s t m hno (fun z h g => (ha z h g).2) h
    (fun z h g => (hb z h g).1) hby.le
  refine finish s t.front.rotate m.left.pass m.right.pass u.1 u.2 marks' ?_
    (fun z _ g hz => (hb z hz g).1) (dropTriple t.bx.symm t.xy
      (hby.le.trans (hb x t.ax.symm t.bx.symm).2))
  intro z _ hz
  apply keepLast t.xy t.by'
  by_cases e : z = a
  · rw [e]; exact hx
  exact (ha z e hz).2.trans hx

end EfRepeat

open EfRepeat Ef1SmallPairs in
theorem ef1_four_repeated_favorite {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C D : Fin 4} {a b c d : Fin (4+2)}
    (hs : Four A B C D)
    (ht : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (ha : Wing (v A) a b)
    (hb : Wing (v B) a b)
    (hm : ∀ z, z ≠ a → v B {z} ≤ v B {b})
    (hc : Room (v C) a b c) (hd : Room (v D) a b d)
    (hu : (v C ∅ ≤ v C {c} ∨ v C {b} ≤ v C ∅) ∧ (v D ∅ ≤ v D {d} ∨ v D {b} ≤ v D ∅) ∨
          (v C ∅ ≤ v C {c} ∨ v C {a} ≤ v C ∅) ∧ (v D ∅ ≤ v D {d} ∨ v D {a} ≤ v D ∅)) :
    Solution v := by
  obtain ⟨r,z,x,y,t,m,cr,dz⟩ := chooseMarks (u:=v C) (w:=v D) ht hc hd
  have step {u : Val} {g h l : Item} (e : u {g} ≤ u {h}) (p : u ∅ ≤ u {g} ∨ u {l} ≤ u ∅) :
      Pass u {h} {l} := p.elim (fun t => dropSingle _ (t.trans e)) (single h)
  have cov : Cover (v C) (v D) a b r z := hu.imp
    (fun h => ⟨step cr h.1,step dz h.2⟩) (fun h => ⟨step cr h.1,step dz h.2⟩)
  by_contra hno
  apply hno
  rcases le_total (v A {a}) (v A {b,x}) with hx|hx
  · exact oneHigh hs t m hno ha hb hm cov hx
  rcases le_total (v A {a}) (v A {b,y}) with hy|hy
  · exact oneHigh hs t.back m.swap hno ha hb hm cov hy
  exact bothLow hs t m hno ha hb hm hx hy

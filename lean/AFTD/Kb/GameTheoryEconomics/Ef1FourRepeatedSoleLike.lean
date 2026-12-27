import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_repeated_sole_like

Topic: fair_division   Node: 079f1a2e1a0a

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

On six items, A and B both rank a weakly above all other singleton items and those others weakly below empty. C and D both rank two other singletons b,c weakly above empty. All remaining singletons are weakly below empty for everyone. Then a complete EF1 allocation exists with one deletion total per comparison.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

namespace EfSole
open Finset EfRepeat Ef1SmallPairs

variable {A B C D I J K L : Agent} {a b c r s t w : Item} {v : Profile} {u : Val} {P : Bag}

def Sole (u : Val) (a : Item) : Prop :=
  ∀ z, z ≠ a → u {z} ≤ u ∅ ∧ u {z} ≤ u {a}

def Second (u : Val) (a b : Item) : Prop := ∀ z, z ≠ a → u {z} ≤ u {b}

def Peak (u : Val) (r s t : Item) : Prop := u {r} ≤ u {t} ∧ u {s} ≤ u {t}

lemma Peak.rev (p : Peak u r s t) : Peak u s r t := ⟨p.2,p.1⟩

lemma peaks (u : Val) (r s t : Item) : Peak u r s t ∨ Peak u r t s ∨ Peak u s t r := by
  rcases le_total (u {r}) (u {s}) with h|h
  · rcases le_total (u {s}) (u {t}) with e|e
    · exact .inl ⟨h.trans e,e⟩
    exact .inr (.inl ⟨h,e⟩)
  rcases le_total (u {r}) (u {t}) with e|e
  · exact .inl ⟨e,h.trans e⟩
  exact .inr (.inr ⟨h,e⟩)

lemma viaMiddle (e : a ≠ b) (f : b ≠ r) (h : u {a,r} ≤ u P) : Pass u P {a,b,r} :=
  Or.inr (Or.inr ⟨b,by simp,by rw [erase_insert_of_ne e]; simpa [f] using h⟩)

lemma viaLast (e : a ≠ r) (f : b ≠ r) (h : u {a,b} ≤ u P) : Pass u P {a,b,r} :=
  Or.inr (Or.inr ⟨r,by simp,by rw [erase_insert_of_ne e,erase_insert_of_ne f]; simpa using h⟩)

structure Scene (v : Profile) (A B C D : Agent) (a b c r s t : Item) : Prop where
  p : Four A B C D
  q : Six a b c r s t
  ha : Sole (v A) a
  hb : Sole (v B) a
  cb : v C ∅ ≤ v C {b}
  cc : v C ∅ ≤ v C {c}
  db : v D ∅ ≤ v D {b}
  dc : v D ∅ ≤ v D {c}
  lr : ∀ i, v i {r} ≤ v i ∅
  ls : ∀ i, v i {s} ≤ v i ∅
  lt' : ∀ i, v i {t} ≤ v i ∅
  no : ¬ Solution v

structure Bounds (v : Profile) (A B C D : Agent) (a b r s t : Item) : Prop where
  bs : v B {a} < v B {b,s}
  bb : v B {a,r} < v B {b}
  ss : v B {a,r} < v B {s}
  ca : v C {a,r} < v C ∅
  da : v D {a,r} < v D ∅
  aa : v A {a,r} < v A {t}

/-- Data for the allocation with the triple abr, leaving w as the singleton. -/
structure Choice (v : Profile) (A B D : Agent) (a b r w : Item) : Prop where
  pairA : v A {b,r} ≤ v A ∅
  pairB : v B {b,r} ≤ v B {w}
  pairD : v D {b,r} ≤ v D ∅
  trA : v A ∅ ≤ v A {a,b,r}
  arD : v D ∅ ≤ v D {a,r}

namespace Scene
variable (h : Scene v A B C D a b c r s t)
include h

lemma front : Scene v B A C D a b c r s t :=
  ⟨h.p.front,h.q,h.hb,h.ha,h.cb,h.cc,h.db,h.dc,h.lr,h.ls,h.lt',h.no⟩
lemma back : Scene v A B D C a b c r s t :=
  ⟨h.p.back,h.q,h.ha,h.hb,h.db,h.dc,h.cb,h.cc,h.lr,h.ls,h.lt',h.no⟩
lemma mark : Scene v A B C D a c b r s t := by
  have q := h.q
  exact ⟨h.p,⟨q.ac,q.ab,q.ad,q.ax,q.ay,q.bc.symm,q.cd,q.cx,q.cy,q.bd,q.bx,q.by',
    q.dx,q.dy,q.xy⟩,h.ha,h.hb,h.cc,h.cb,h.dc,h.db,h.lr,h.ls,h.lt',h.no⟩
lemma rs : Scene v A B C D a b c s r t := by
  have q := h.q
  exact ⟨h.p,⟨q.ab,q.ac,q.ax,q.ad,q.ay,q.bc,q.bx,q.bd,q.by',q.cx,q.cd,q.cy,
    q.dx.symm,q.xy,q.dy⟩,h.ha,h.hb,h.cb,h.cc,h.db,h.dc,h.ls,h.lr,h.lt',h.no⟩
lemma st : Scene v A B C D a b c r t s :=
  ⟨h.p,h.q.back,h.ha,h.hb,h.cb,h.cc,h.db,h.dc,h.lr,h.lt',h.ls,h.no⟩

lemma seconds : Second (v B) a b ∨ Second (v B) a c := by
  let S : Finset Item := univ.erase a
  have hS : S.Nonempty := ⟨b,mem_erase.mpr ⟨h.q.ab.symm,mem_univ _⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_max_image S (fun z => v B {z}) hS
  have ja : j ≠ a := (mem_erase.mp hj).1
  have mx : Second (v B) a j := fun z ne => hm z (mem_erase.mpr ⟨ne,mem_univ _⟩)
  by_cases jb : j = b
  · subst j
    exact .inl mx
  by_cases jc : j = c
  · subst j
    exact .inr mx
  exact (h.no (ef1_four_repeated_favorite h.p
    ⟨ja.symm,h.q.ab,h.q.ac,jb,jc,h.q.bc⟩
    (fun z ne _ => h.ha z ne) (fun z ne _ => h.hb z ne) mx
    (.inl h.cb) (.inl h.dc) (.inl ⟨.inl h.cb,.inl h.dc⟩))).elim

/-- The fourth observer can take c on any of these splits. -/
lemma pairs (p : Four I J K D)
    (hi : Fine (v I) {a,r} {b,s} {t} {c})
    (hj : Fine (v J) {b,s} {a,r} {t} {c})
    (hk : Fine (v K) {t} {a,r} {b,s} {c}) : False := by
  have q := h.q
  have e : Six a b t c r s :=
    ⟨q.ab,q.ay,q.ac,q.ad,q.ax,q.by',q.bc,q.bd,q.bx,q.cy.symm,q.dy.symm,q.xy.symm,
      q.cd,q.cx,q.dx⟩
  exact h.no (pairs4 p e hi hj hk
    ⟨dropPair q.ad ((h.lr D).trans h.dc),dropPair q.bx ((h.ls D).trans h.dc),
      dropSingle _ h.dc⟩)

lemma triple (p : Four I J K L)
    (hi : Fine (v I) {a,b,r} {t} {s} {c})
    (hj : Fine (v J) {t} {a,b,r} {s} {c})
    (hk : Fine (v K) {s} {a,b,r} {t} {c})
    (hl : Fine (v L) {c} {a,b,r} {t} {s}) : False := by
  have q := h.q
  have e : Six a b s c t r :=
    ⟨q.ab,q.ax,q.ac,q.ay,q.ad,q.bx,q.bc,q.by',q.bd,q.cx.symm,q.xy,q.dx.symm,
      q.cy,q.cd,q.dy.symm⟩
  exact h.no (triple4 p e hi hj hk hl)

lemma mixed (p : Four I J K L)
    (hi : Fine (v I) {a,b,r} {t} {c,s} ∅)
    (hj : Fine (v J) {t} {a,b,r} {c,s} ∅)
    (hk : Fine (v K) {c,s} {a,b,r} {t} ∅)
    (hl : Fine (v L) ∅ {a,b,r} {t} {c,s}) : False := by
  apply h.no
  apply give p _ hi hj hk hl
  have q := h.q
  intro z
  rcases q.all z with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [q.ab,q.ac,q.ad,q.ax,q.ay,q.bc,q.bd,q.bx,q.by',q.cd,q.cx,q.cy,q.dx,q.dy,q.xy,
      q.ab.symm,q.ac.symm,q.ad.symm,q.ax.symm,q.ay.symm,q.bc.symm,q.bd.symm,q.bx.symm,
      q.by'.symm,q.cd.symm,q.cx.symm,q.cy.symm,q.dx.symm,q.dy.symm,q.xy.symm]

lemma sit (p : Peak (v A) r s t) : Fine (v A) {t} {a,r} {b,s} {c} :=
  ⟨dropPair h.q.ad p.1,dropPair h.q.bx p.2,single _ (h.ha _ h.q.ac.symm).1⟩

lemma lowerPair (p : Peak (v A) r s t) (bs : v B {a} ≤ v B {b,s}) :
    v C {a,r} < v C ∅ := by
  apply lt_of_not_ge
  intro e
  have q := h.q
  exact h.pairs h.p.front.middle.front
    ⟨dropPair q.bx ((h.ls C).trans e),dropSingle _ e,dropSingle _ e⟩
    ⟨dropPair q.ad ((h.hb _ q.ad.symm).2.trans bs),.inl ((h.hb _ q.ay.symm).2.trans bs),
      .inl ((h.hb _ q.ac.symm).2.trans bs)⟩ (h.sit p)

lemma bounds (p : Peak (v A) r s t) (bc : v C {c} ≤ v C {b})
    (low : v C {a,r} ≤ v C {b}) : Bounds v A B C D a b r s t := by
  have q := h.q
  have bad : ¬ Pass (v B) {a,r} {b,s} := by
    intro g
    exact h.pairs h.p.front.middle
      ⟨g,own q.ad (h.hb _ q.ay.symm).2,own q.ad (h.hb _ q.ac.symm).2⟩
      ⟨own q.bx low,own q.bx ((h.lt' C).trans h.cb),own q.bx bc⟩ (h.sit p)
  have bs : v B {a} < v B {b,s} := lt_of_not_ge fun e => bad (own q.ad e)
  have bb : v B {a,r} < v B {b} := lt_of_not_ge fun e => bad (dropFirst q.bx e)
  have ss : v B {a,r} < v B {s} := lt_of_not_ge fun e => bad (dropPair q.bx e)
  refine ⟨bs,bb,ss,h.lowerPair p bs.le,h.back.lowerPair p bs.le,lt_of_not_ge ?_⟩
  intro e
  have ar := ss.le.trans (h.ls B)
  rcases le_total (v B {s}) (v B {t}) with f|f
  · exact h.pairs h.p.middle
      ⟨dropPair q.bx (p.2.trans e),own q.ad (h.ha _ q.ay.symm).2,
        own q.ad (h.ha _ q.ac.symm).2⟩
      ⟨own q.bx low,own q.bx ((h.lt' C).trans h.cb),own q.bx bc⟩
      ⟨single _ ar,dropPair q.bx f,single _ (h.hb _ q.ac.symm).1⟩
  exact h.st.pairs h.p.middle
    ⟨dropPair q.by' e,own q.ad (h.ha _ q.ax.symm).2,own q.ad (h.ha _ q.ac.symm).2⟩
    ⟨own q.by' low,own q.by' ((h.ls C).trans h.cb),own q.by' bc⟩
    ⟨single _ ar,dropPair q.by' f,single _ (h.hb _ q.ac.symm).1⟩

lemma nextLow (bc : v C {c} ≤ v C {b}) (g : Bounds v A B C D a b r s t) :
    v C {a,s} < v C {b} := by
  apply lt_of_not_ge
  intro e
  have q := h.q
  have z : Six a r b c t s :=
    ⟨q.ad,q.ab,q.ac,q.ay,q.ax,q.bd.symm,q.cd.symm,q.dy,q.dx,q.bc,q.by',q.bx,
      q.cy,q.cx,q.xy.symm⟩
  exact h.no (triple4 h.p.middle.front z
    ⟨keepSecond q.ad q.dx (((h.lt' C).trans h.cb).trans e),keepSecond q.ad q.dx e,
      keepSecond q.ad q.dx (bc.trans e)⟩
    ⟨viaLast q.ax q.dx g.aa.le,single _ (h.ha _ q.ab.symm).1,single _ (h.ha _ q.ac.symm).1⟩
    ⟨viaLast q.ax q.dx g.bb.le,single _ (h.lt' B),single _ (h.hb _ q.ac.symm).1⟩
    ⟨viaLast q.ax q.dx (g.da.le.trans h.dc),dropSingle _ h.dc,dropSingle _ h.dc⟩)

lemma shortTriple (aa : v A {a,r} ≤ v A {t}) (ss : v B {a,r} ≤ v B {s})
    (da : v D {a,r} ≤ v D ∅) :
    v C {a,b,r} < v C ∅ ∧ v C {b,r} < v C {c} := by
  have q := h.q
  have bad : ¬ Fine (v C) {a,b,r} {t} {s} {c} := by
    intro g
    exact h.triple h.p.middle.front g
      ⟨viaMiddle q.ab q.bd aa,single _ (h.ls A),single _ (h.ha _ q.ac.symm).1⟩
      ⟨viaMiddle q.ab q.bd ss,single _ (h.lt' B),single _ (h.hb _ q.ac.symm).1⟩
      ⟨viaMiddle q.ab q.bd (da.trans h.dc),dropSingle _ h.dc,dropSingle _ h.dc⟩
  refine ⟨lt_of_not_ge (fun e => bad ⟨dropSingle _ e,dropSingle _ e,dropSingle _ e⟩),
    lt_of_not_ge ?_⟩
  intro e
  exact bad ⟨keepTriple q.ab q.ad (((h.lt' C).trans h.cc).trans e),
    keepTriple q.ab q.ad (((h.ls C).trans h.cc).trans e),keepTriple q.ab q.ad e⟩

lemma positiveChoice (p : Peak (v A) r s t)
    (aa : v A {a,r} ≤ v A {t}) (ss : v B {a,r} ≤ v B {s})
    (ca : v C {a,r} ≤ v C ∅)
    (pos : v B ∅ ≤ v B {b,r}) (best : v B {c,s} ≤ v B {b,r}) : False := by
  have q := h.q
  have da := (h.back.shortTriple aa ss ca).1.le.trans h.dc
  exact h.mixed h.p.front.back
    ⟨keepTriple q.ab q.ad ((h.lt' B).trans pos),keepTriple q.ab q.ad best,keepTriple q.ab q.ad pos⟩
    ⟨viaMiddle q.ab q.bd aa,dropPair q.cx p.2,single _ le_rfl⟩
    ⟨own q.cx da,own q.cx ((h.lt' D).trans h.dc),own q.cx h.dc⟩
    ⟨viaMiddle q.ab q.bd ca,.inl (h.lt' C),dropPair q.cx (h.ls C)⟩

lemma lowA (p : Peak (v A) r s t) (br : v B {a} ≤ v B {b,r}) (w : v C {b,r} ≤ v C {c}) :
    v C {a} < v C {c} := by
  apply lt_of_not_ge
  intro e
  have q := h.q
  exact h.rs.pairs h.p.front.middle.front
    ⟨own q.ax (w.trans e),own q.ax (((h.lt' C).trans h.cc).trans e),own q.ax e⟩
    ⟨dropPair q.ax ((h.hb _ q.ax.symm).2.trans br),.inl ((h.hb _ q.ay.symm).2.trans br),
      .inl ((h.hb _ q.ac.symm).2.trans br)⟩ (h.rs.sit p.rev)

/-- If neither remaining pair beats empty for B, A and B can take singletons.
This does not assume that either of them likes a. -/
lemma negativeChoices (p : Peak (v A) r s t) (bc : v C {c} ≤ v C {b})
    (g : Bounds v A B C D a b r s t) (f : Bounds v A B C D a b s r t)
    (br : v B {b,r} ≤ v B ∅) (cs : v B {c,s} ≤ v B ∅) : False := by
  have q := h.q
  have cbr := (h.shortTriple g.aa.le g.ss.le g.da.le).2.le
  have dbr := (h.back.shortTriple g.aa.le g.ss.le g.ca.le).2.le
  have ccs := (h.mark.rs.shortTriple f.aa.le f.ss.le f.da.le).2.le
  have ca := (h.lowA p f.bs.le cbr).le.trans bc
  have da := (h.back.lowA p f.bs.le dbr).le
  have z : Six b c a t r s :=
    ⟨q.bc,q.ab.symm,q.by',q.bd,q.bx,q.ac.symm,q.cy,q.cd,q.cx,q.ay,q.ad,q.ax,
      q.dy.symm,q.xy.symm,q.dx⟩
  exact h.no (pairs4 h.p.middle.front.back.middle z
    ⟨own q.bd ccs,own q.bd ca,own q.bd ((h.lt' C).trans h.cb)⟩
    ⟨own q.cx dbr,own q.cx da,own q.cx ((h.lt' D).trans h.dc)⟩
    ⟨dropPair q.bd (h.ha _ q.ad.symm).2,dropPair q.cx (h.ha _ q.ax.symm).2,
      .inl (h.ha _ q.ay.symm).2⟩
    ⟨single _ br,single _ cs,single _ (f.bs.le.trans br)⟩)

lemma above (p : Peak (v A) r s t) (bc : v C {c} ≤ v C {b}) : v C {b} < v C {a,r} := by
  apply lt_of_not_ge
  intro low
  have g := h.bounds p bc low
  have f := h.rs.bounds p.rev bc (h.nextLow bc g).le
  rcases le_total (v B {c,s}) (v B {b,r}) with e|e
  · rcases le_total (v B ∅) (v B {b,r}) with z|z
    · exact h.positiveChoice p g.aa.le g.ss.le g.ca.le z e
    exact h.negativeChoices p bc g f z (e.trans z)
  rcases le_total (v B ∅) (v B {c,s}) with z|z
  · exact h.mark.rs.positiveChoice p.rev f.aa.le f.ss.le f.ca.le z e
  exact h.negativeChoices p bc g f (e.trans z) z

lemma beats (p : Peak (v A) r s t) : v C {c} ≤ v C {a,r} := by
  rcases le_total (v C {c}) (v C {b}) with bc|bc
  · exact bc.trans (h.above p bc).le
  exact (h.mark.above p bc).le

lemma avoid (e : v B {s} ≤ v B {t}) : v D {c} ≤ v D {a,s} := by
  rcases le_total (v B {r}) (v B {t}) with d|d
  · exact h.front.back.rs.beats ⟨e,d⟩
  exact h.front.back.rs.st.beats ⟨e.trans d,d⟩

lemma secondMove (p : Peak (v A) r s t) (m : Second (v B) a b) :
    v B {b,r} < v B {s} := by
  apply lt_of_not_ge
  intro e
  have q := h.q
  have pos := h.cc.trans (h.rs.beats p.rev)
  exact h.rs.pairs h.p.front.middle.front
    ⟨dropPair q.bd ((h.lr C).trans pos),dropSingle _ pos,dropSingle _ pos⟩
    ⟨dropPair q.ax e,own q.bd (m _ q.ay.symm),own q.bd (m _ q.ac.symm)⟩
    (h.rs.sit p.rev)

lemma zeroC (p : Peak (v A) r s t) (m : Second (v B) a b) :
    v C {b,r} < v C ∅ := by
  apply lt_of_not_ge
  intro e
  have q := h.q
  have br := (h.secondMove p m).le.trans (h.hb _ q.ax.symm).2
  exact h.rs.pairs h.p.front.middle
    ⟨own q.ax br,own q.ax (h.hb _ q.ay.symm).2,own q.ax (h.hb _ q.ac.symm).2⟩
    ⟨dropPair q.ax ((h.ls C).trans e),dropSingle _ e,dropSingle _ e⟩
    (h.rs.sit p.rev)

lemma tripleMove (p : Peak (v A) r s t) (m : Second (v B) a b) :
    v A {t} < v A {b,r} ∧ v A ∅ < v A {a,b,r} := by
  have q := h.q
  have ca := h.beats p
  have z := h.cc.trans ca
  have bad : ¬ Pass (v A) {t} {a,b,r} := by
    intro g
    exact h.triple h.p.middle.front
      ⟨keepSecond q.ab q.bd ((h.lt' C).trans z),keepSecond q.ab q.bd ((h.ls C).trans z),
        keepSecond q.ab q.bd ca⟩
      ⟨g,single _ (h.ls A),single _ (h.ha _ q.ac.symm).1⟩
      ⟨dropTriple q.ab q.ad (h.secondMove p m).le,single _ (h.lt' B),single _ (h.hb _ q.ac.symm).1⟩
      ⟨dropTriple q.ab q.ad ((h.back.zeroC p m).le.trans h.dc),dropSingle _ h.dc,dropSingle _ h.dc⟩
  exact ⟨lt_of_not_ge (fun e => bad (dropTriple q.ab q.ad e)),
    lt_of_not_ge (fun e => bad (single _ e))⟩

lemma zeroTry (e : v B {s} ≤ v B {t}) (br : v B {b,r} ≤ v B ∅)
    (pos : v A ∅ ≤ v A {b,r}) : False := by
  have q := h.q
  have da := h.dc.trans (h.avoid e)
  exact h.back.rs.pairs h.p.back.middle.front
    ⟨dropPair q.bd ((h.lr D).trans da),dropSingle _ da,dropSingle _ da⟩
    ⟨dropPair q.ax ((h.ls A).trans pos),dropSingle _ pos,dropSingle _ pos⟩
    ⟨dropPair q.ax e,single _ br,single _ (h.hb _ q.ac.symm).1⟩

lemma zeroA (p : Peak (v A) r s t) (m : Second (v B) a b) : v A {b,r} < v A ∅ := by
  apply lt_of_not_ge
  intro pos
  have br := (h.secondMove p m).le.trans (h.ls B)
  rcases le_total (v B {s}) (v B {t}) with e|e
  · exact h.zeroTry e br pos
  exact h.st.zeroTry e br pos

lemma assemble (p : Peak (v A) r s t) (m : Second (v B) a b) (e : v B {s} ≤ v B {w}) :
    Choice v A B D a b r w :=
  ⟨(h.zeroA p m).le,(h.secondMove p m).le.trans e,(h.back.zeroC p m).le,
    (h.tripleMove p m).2.le,h.dc.trans (h.back.beats p)⟩

lemma together (g : Choice v A B D a b r t) (f : Choice v B A D a c s t) : False := by
  have q := h.q
  have cmp : v C {b,r} < v C {c,s} := by
    apply lt_of_not_ge
    intro e
    exact h.mark.rs.mixed h.p.front
      ⟨dropSingle _ f.trA,dropPair q.bd ((h.lr B).trans f.trA),.inl f.trA⟩
      ⟨dropTriple q.ac q.ax f.pairB,single _ g.pairA,single _ le_rfl⟩
      ⟨dropTriple q.ac q.ax e,own q.bd ((h.lt' C).trans h.cb),own q.bd h.cb⟩
      ⟨dropTriple q.ac q.ax f.pairD,.inl (h.lt' D),dropPair q.bd (h.lr D)⟩
  have ad := g.arD
  exact h.mixed h.p.back.middle.front.middle.back
    ⟨keepSecond q.ab q.bd ((h.lt' D).trans ad),keepSecond q.ab q.bd (f.pairD.trans ad),
      keepSecond q.ab q.bd ad⟩
    ⟨dropTriple q.ab q.ad g.pairB,single _ f.pairA,single _ le_rfl⟩
    ⟨dropTriple q.ab q.ad cmp.le,own q.cx ((h.lt' C).trans h.cc),own q.cx h.cc⟩
    ⟨dropTriple q.ab q.ad g.pairA,.inl (h.lt' A),dropPair q.cx (h.ls A)⟩

lemma samePeak (p : Peak (v A) r s t) (d : Peak (v B) r s t) (m : Second (v B) a b) :
    False := by
  rcases h.front.seconds with l|l
  · exact (h.tripleMove p m).1.not_ge ((h.front.secondMove d l).le.trans p.2)
  exact h.together (h.assemble p m d.2) (h.front.mark.rs.assemble d.rev l p.1)

lemma diffPeak (p : Peak (v A) r t s) (d : Peak (v B) s t r) (m : Second (v B) a b) :
    False := by
  rcases h.front.seconds with l|l
  · exact (h.st.rs.tripleMove p.rev m).1.not_ge (h.front.rs.st.rs.secondMove d.rev l).le
  exact h.together (h.st.assemble p m le_rfl) (h.front.mark.rs.st.assemble d l le_rfl)

lemma pickB (p : Peak (v A) r s t) (m : Second (v B) a b) : False := by
  rcases peaks (v B) r s t with d|d|d
  · exact h.samePeak p d m
  · exact h.rs.st.diffPeak p.rev d.rev m
  exact h.st.diffPeak p d.rev m

lemma pickA (m : Second (v B) a b) : False := by
  rcases peaks (v A) r s t with p|p|p
  · exact h.pickB p m
  · exact h.st.pickB p m
  exact h.rs.st.pickB p m

lemma finish : False := by
  rcases h.seconds with m|m
  · exact h.pickA m
  exact h.mark.pickA m

end Scene
end EfSole

open EfSole EfRepeat Ef1SmallPairs in
theorem ef1_four_repeated_sole_like {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C D : Fin 4} {a b c x y z : Fin (4+2)}
    (hs : Four A B C D) (ht : Six a b c x y z)
    (ha : ∀ j, j ≠ a → v A {j} ≤ v A ∅ ∧ v A {j} ≤ v A {a})
    (hb : ∀ j, j ≠ a → v B {j} ≤ v B ∅ ∧ v B {j} ≤ v B {a})
    (hc : v C ∅ ≤ v C {b} ∧ v C ∅ ≤ v C {c})
    (hd : v D ∅ ≤ v D {b} ∧ v D ∅ ≤ v D {c})
    (hl : ∀ i, v i {x} ≤ v i ∅ ∧ v i {y} ≤ v i ∅ ∧ v i {z} ≤ v i ∅) :
    Solution v := by
  by_contra hno
  have h : Scene v A B C D a b c x y z :=
    ⟨hs,ht,ha,hb,hc.1,hc.2,hd.1,hd.2,fun i => (hl i).1,fun i => (hl i).2.1,
      fun i => (hl i).2.2,hno⟩
  exact h.finish

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourOneFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourComplementaryMarks
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Ef1FourPositiveUnion
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_single_supporter

Topic: fair_division   Node: 6cd046a727a4

Provenance: helper lemma. For the six-item case of OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Auxiliary lemma of the singleton eligibility argument.

On six items, call a singleton eligible if at least as valuable as empty or tied for best singleton. Suppose distinct a, b each qualify for someone. Only one agent D can have any other eligible items, and c outside a,b qualifies for D. For D all remaining singleton items are at most empty. Then a complete four-agent EF1 allocation exists with one deletion total per comparison.
-/

namespace EfAlt
open EfRepeat Ef1SmallPairs Finset
variable {v : Profile} {A B C D : Agent} {a b c t r s : Item}

/-- The slots are ordered as in the split with pairs ar,bs and singles t,c. -/
structure Split (v : Profile) (A B C D : Agent) (a b t c r s : Item) : Prop where
  f : Four A B C D
  h : Six a b t c r s
  ha : ∀ z, z ≠ a → v A {z} ≤ v A ∅ ∧ v A {z} ≤ v A {a}
  hb : ∀ z, z ≠ a → v B {z} ≤ v B ∅ ∧ v B {z} ≤ v B {a}
  secA : ∀ z, z ≠ a → v A {z} ≤ v A {c}
  secB : ∀ z, z ≠ a → v B {z} ≤ v B {c}
  hc : Wing (v C) b a
  db : Support (v D) b
  dc : Support (v D) c
  lo : ∀ z, Rest a b z → z ≠ c → v D {z} ≤ v D ∅
  pick : Pick (v A) a b c t
  no : ¬ Solution v

lemma permuteB (h : Six a b t c r s) : Six a c t b r s :=
  ⟨h.ad,h.ac,h.ab,h.ax,h.ay,h.cd.symm,h.bd.symm,h.dx,h.dy,h.bc.symm,h.cx,h.cy,h.bx,h.by',h.xy⟩

lemma permuteR (h : Six a b t c r s) : Six a r b c t s :=
  ⟨h.ax,h.ab,h.ad,h.ac,h.ay,h.bx.symm,h.dx.symm,h.cx.symm,h.xy,h.bd,h.bc,h.by',h.cd.symm,h.dy,h.cy⟩

lemma eraseMid {u : Val} {P : Bag} (e : a ≠ b) (d : b ≠ r) (h : u {a,r} ≤ u P) :
    Pass u P {a,b,r} :=
  Or.inr (Or.inr ⟨b,by simp,by rw [erase_insert_of_ne e]; simpa [d] using h⟩)

lemma supportAbove {u : Val} (hs : Support u a) (h : u {r} ≤ u ∅) : u {r} ≤ u {a} :=
  hs.elim h.trans (fun g => g r)

lemma supportPair {u : Val} {P : Bag} (hs : Support u a) (h : u {a} ≤ u P) (z : Item) :
    Pass u P {z} :=
  hs.elim (fun g => dropSingle z (g.trans h)) (fun g => Or.inl ((g z).trans h))

namespace Split
variable (p : Split v A B C D a b t c r s)
include p

lemma swap : Split v A B C D a b t c s r :=
  ⟨p.f,p.h.back,p.ha,p.hb,p.secA,p.secB,p.hc,p.db,p.dc,p.lo,p.pick,p.no⟩

lemma topR : v A {r} ≤ v A {t} := p.pick _ p.h.U p.h.dx.symm
lemma topS : v A {s} ≤ v A {t} := p.pick _ p.h.W p.h.dy.symm

lemma fromC (z : Item) (hz : Rest a b z) : v C {z} ≤ v C ∅ ∧ v C {z} ≤ v C {b} :=
  p.hc z hz.2 hz.1

lemma fromB (z : Item) (hz : Rest a b z) (e : z ≠ c) : v D {z} ≤ v D {b} :=
  supportAbove p.db (p.lo _ hz e)

lemma fromD (z : Item) (hz : Rest a b z) (e : z ≠ c) : v D {z} ≤ v D {c} :=
  supportAbove p.dc (p.lo _ hz e)

lemma first (hr : v C {a,r} ≤ v C {b}) :
    v B {a} ≤ v B {b,s} ∧ v B {a,r} ≤ v B {b} ∧ v B {a,r} ≤ v B {s} := by
  have h := p.h
  have bad : ¬ Pass (v B) {a,r} {b,s} := by
    intro ok
    apply p.no
    exact pairs4 p.f.cycle h
      ⟨ok,own h.ax (p.hb _ h.ac.symm).2,own h.ax (p.hb _ h.ad.symm).2⟩
      ⟨own h.by' hr,own h.by' (p.fromC _ h.R).2,own h.by' (p.fromC _ h.X).2⟩
      ⟨dropPair h.ax p.topR,dropPair h.by' p.topS,single _ (p.ha _ h.ad.symm).1⟩
      ⟨dropPair h.ax (p.fromD _ h.U h.dx.symm),dropPair h.by' (p.fromD _ h.W h.dy.symm),
        p.dc.pass _⟩
  exact ⟨le_of_not_ge (fun g => bad (own h.ax g)),
    le_of_not_ge (fun g => bad (dropFirst h.by' g)),
    le_of_not_ge (fun g => bad (dropPair h.by' g))⟩

lemma boundD (hb : v B {a,r} ≤ v B {b}) : v D {a,r} ≤ v D {c} := by
  have h := p.h
  apply le_of_not_ge
  intro g
  apply p.no
  exact pairs4 p.f.reserve.front.middle (permuteB h)
    ⟨dropPair h.dy ((p.fromD _ h.W h.dy.symm).trans g),supportPair p.dc g _,supportPair p.dc g _⟩
    ⟨own h.dy (hb.trans (p.secB _ h.ab.symm)),own h.dy (p.secB _ h.ac.symm),
      own h.dy (p.secB _ h.ab.symm)⟩
    ⟨dropPair h.ax p.topR,dropPair h.dy p.topS,single _ (p.ha _ h.ab.symm).1⟩
    ⟨dropPair h.ax (p.fromC _ h.U).2,dropPair h.dy (p.fromC _ h.W).2,Or.inl (p.fromC _ h.R).2⟩

lemma boundA (hc : v C {a,r} ≤ v C {b}) (hb : v B {a,r} ≤ v B {b}) :
    v A {a,r} ≤ v A {t} := by
  have h := p.h
  apply le_of_not_ge
  intro g
  apply p.no
  have move {u w : Item} (q : Six a b u c r w) (e : v B {w} ≤ v B {u})
      (l : v A {w} ≤ v A {t}) : Solution v :=
    pairs4 p.f.middle q
      ⟨dropPair q.by' (l.trans g),own q.ax (p.ha _ q.ac.symm).2,own q.ax (p.ha _ q.ad.symm).2⟩
      ⟨own q.by' hc,own q.by' (p.fromC _ q.R).2,own q.by' (p.fromC _ q.X).2⟩
      ⟨single _ (hb.trans (p.hb _ q.ab.symm).1),dropPair q.by' e,single _ (p.hb _ q.ad.symm).1⟩
      ⟨dropPair q.ax (p.fromD _ q.U q.dx.symm),dropPair q.by' (p.fromD _ q.W q.dy.symm),
        p.dc.pass _⟩
  rcases le_total (v B {s}) (v B {t}) with e|e
  · exact move h e p.topS
  exact move h.turn e le_rfl

/-- If ar were below b, then as would be as well. The singletons compare to ars via ar. -/
lemma passToS (ha : v A {a,r} ≤ v A {t}) (hb : v B {a,r} ≤ v B {b})
    (hd : v D {a,r} ≤ v D {c}) : v C {a,s} ≤ v C {b} := by
  have h := p.h
  apply le_of_not_ge
  intro g
  apply p.no
  exact triple4 p.f.third (permuteR h)
    ⟨keepSecond h.ax h.xy ((p.fromC _ h.R).2.trans g),keepSecond h.ax h.xy g,
      keepSecond h.ax h.xy ((p.fromC _ h.X).2.trans g)⟩
    ⟨dropLast h.ay h.xy ha,single _ (p.ha _ h.ab.symm).1,single _ (p.ha _ h.ad.symm).1⟩
    ⟨dropLast h.ay h.xy hb,single _ (p.hb _ h.ac.symm).1,single _ (p.hb _ h.ad.symm).1⟩
    ⟨dropLast h.ay h.xy hd,p.dc.pass _,p.dc.pass _⟩

lemma force : v C {b} ≤ v C {a,r} := by
  have h := p.h
  apply le_of_not_ge
  intro hr
  obtain ⟨_,hb,hs⟩ := p.first hr
  have hd := p.boundD hb
  have ha := p.boundA hr hb
  have high := (p.swap.first (p.passToS ha hb hd)).1
  have down : v C {a,b,r} ≤ v C ∅ := by
    apply le_of_not_ge
    intro g
    apply p.no
    exact triple4 p.f.third h.back.exchange
      ⟨dropSingle _ g,dropSingle _ g,dropSingle _ g⟩
      ⟨eraseMid h.ab h.bx ha,single _ (p.ha _ h.ay.symm).1,single _ (p.ha _ h.ad.symm).1⟩
      ⟨eraseMid h.ab h.bx hs,single _ (p.hb _ h.ac.symm).1,single _ (p.hb _ h.ad.symm).1⟩
      ⟨eraseMid h.ab h.bx hd,p.dc.pass _,p.dc.pass _⟩
  apply p.no
  exact triple4 p.f.front h.back.exchange
    ⟨keepTriple h.ab h.ax ((p.hb _ h.ac.symm).2.trans high),
      keepTriple h.ab h.ax ((p.hb _ h.ay.symm).2.trans high),
      keepTriple h.ab h.ax ((p.hb _ h.ad.symm).2.trans high)⟩
    ⟨eraseMid h.ab h.bx ha,single _ (p.ha _ h.ay.symm).1,single _ (p.ha _ h.ad.symm).1⟩
    ⟨single _ down,single _ (p.fromC _ h.R).1,single _ (p.fromC _ h.X).1⟩
    ⟨eraseMid h.ab h.bx hd,p.dc.pass _,p.dc.pass _⟩

/-- Holding br need not allow B to retain b against c. It suffices to rule out
both high thresholds for br by using its full value. -/
lemma brBounds : v B {b,r} ≤ v B {a} ∧ v B {b,r} ≤ v B ∅ := by
  have h := p.h
  have g := p.swap.force
  have bad (hi : ∀ z, z ≠ a → v B {z} ≤ v B {b,r}) : False := by
    apply p.no
    exact pairs4 p.f.cycle h.front
      ⟨dropPair h.ay (hi _ h.ay.symm),Or.inl (hi _ h.ac.symm),Or.inl (hi _ h.ad.symm)⟩
      ⟨dropFirst h.bx g,Or.inl ((p.fromC _ h.R).2.trans g),Or.inl ((p.fromC _ h.X).2.trans g)⟩
      ⟨dropPair h.bx p.topR,dropPair h.ay p.topS,single _ (p.ha _ h.ad.symm).1⟩
      ⟨dropPair h.bx (p.fromD _ h.U h.dx.symm),dropPair h.ay (p.fromD _ h.W h.dy.symm),
        p.dc.pass _⟩
  exact ⟨le_of_not_ge (fun e => bad (fun z za => (p.hb z za).2.trans e)),
    le_of_not_ge (fun e => bad (fun z za => (p.hb z za).1.trans e))⟩

lemma crBound : v B {c,r} ≤ v B {s} := by
  have h := p.h
  have g := p.swap.force
  apply le_of_not_ge
  intro e
  apply p.no
  exact pairs4 p.f.cycle (permuteB h).front
    ⟨dropPair h.ay e,own h.dx (p.secB _ h.ac.symm),own h.dx (p.secB _ h.ab.symm)⟩
    ⟨dropPair h.dx ((p.fromC _ h.U).2.trans g),Or.inl ((p.fromC _ h.R).2.trans g),Or.inl g⟩
    ⟨dropPair h.dx p.topR,dropPair h.ay p.topS,single _ (p.ha _ h.ab.symm).1⟩
    ⟨dropPair h.dx (p.fromB _ h.U h.dx.symm),dropPair h.ay (p.fromB _ h.W h.dy.symm),
      p.db.pass _⟩

lemma crLow : v D {c,r} ≤ v D {b} := by
  have h := p.h
  apply le_of_not_ge
  intro e
  apply p.no
  exact pairs4 p.f.back.cycle (permuteB h).back
    ⟨own h.ay (p.crBound.trans (p.hb _ h.ay.symm).2),own h.ay (p.hb _ h.ac.symm).2,
      own h.ay (p.hb _ h.ab.symm).2⟩
    ⟨dropPair h.ay ((p.fromB _ h.W h.dy.symm).trans e),
      Or.inl ((p.fromB _ h.R h.cd).trans e),Or.inl e⟩
    ⟨dropPair h.ay p.topS,dropPair h.dx p.topR,single _ (p.ha _ h.ab.symm).1⟩
    ⟨dropPair h.ay (p.fromC _ h.W).2,dropPair h.dx (p.fromC _ h.U).2,Or.inl (p.fromC _ h.R).2⟩

lemma brLow : v C {b,r} ≤ v C ∅ := by
  have h := p.h
  apply le_of_not_ge
  intro e
  apply p.no
  exact pairs4 p.f.cycle h.back
    ⟨own h.ay p.brBounds.1,own h.ay (p.hb _ h.ac.symm).2,own h.ay (p.hb _ h.ad.symm).2⟩
    ⟨dropPair h.ay ((p.fromC _ h.W).1.trans e),dropSingle _ e,dropSingle _ e⟩
    ⟨dropPair h.ay p.topS,dropPair h.bx p.topR,single _ (p.ha _ h.ad.symm).1⟩
    ⟨dropPair h.ay (p.fromD _ h.W h.dy.symm),dropPair h.bx (p.fromD _ h.U h.dx.symm),
      p.dc.pass _⟩

/-- The empty threshold lets C drop s against at without imposing any order
on the three low items in C's ranking. -/
lemma extra (e : v B {t} ≤ v B {s}) : v C {b} ≤ v C {a,t} ∨ v C ∅ ≤ v C {a,t} := by
  have h := p.h
  rcases le_total (v C {b}) (v C {a,t}) with g|g
  · exact Or.inl g
  right
  apply le_of_not_ge
  intro lo
  have hi : v A {a} ≤ v A {b,r} := by
    apply le_of_not_ge
    intro q
    apply p.no
    exact pairs4 p.f.middle h.back.exchange
      ⟨own h.ac q,own h.ac (p.ha _ h.ay.symm).2,own h.ac (p.ha _ h.ad.symm).2⟩
      ⟨own h.bx g,own h.bx (p.fromC _ h.W).2,own h.bx (p.fromC _ h.X).2⟩
      ⟨dropPair h.ac e,single _ p.brBounds.2,single _ (p.hb _ h.ad.symm).1⟩
      ⟨dropPair h.ac (p.fromD _ h.R h.cd),dropPair h.bx (p.fromD _ h.U h.dx.symm),
        p.dc.pass _⟩
  apply p.no
  exact pairs4 p.f h.back.exchange.front.back
    ⟨dropFirst h.ac hi,Or.inl ((p.ha _ h.ay.symm).2.trans hi),Or.inl ((p.ha _ h.ad.symm).2.trans hi)⟩
    ⟨own h.ac p.brBounds.1,own h.ac (p.hb _ h.ay.symm).2,own h.ac (p.hb _ h.ad.symm).2⟩
    ⟨single _ p.brLow,single _ lo,single _ (p.fromC _ h.X).1⟩
    ⟨dropPair h.bx (p.fromD _ h.U h.dx.symm),dropPair h.ac (p.fromD _ h.R h.cd),
      p.dc.pass _⟩

lemma cross {u w : Item} (q : Six a b u c r w) (e : v B {w} ≤ v B {u})
    (l : v A {w} ≤ v A {t}) (g : v C {b} ≤ v C {a,w} ∨ v C ∅ ≤ v C {a,w}) :
    v A {c,r} ≤ v A {t} := by
  apply le_of_not_ge
  intro hi
  apply p.no
  have hw : ∀ z, Rest a b z → v C {z} ≤ v C {a,w} :=
    fun z hz => g.elim (p.fromC _ hz).2.trans (p.fromC _ hz).1.trans
  exact pairs4 p.f.middle (permuteB q).front
    ⟨dropPair q.ay (l.trans hi),own q.dx (p.secA _ q.ac.symm),own q.dx (p.secA _ q.ab.symm)⟩
    ⟨dropPair q.dx (hw _ q.U),Or.inl (hw _ q.R),g.elim Or.inl (dropSingle _)⟩
    ⟨single _ (p.crBound.trans (p.hb _ p.h.ay.symm).1),dropPair q.ay e,
      single _ (p.hb _ q.ab.symm).1⟩
    ⟨dropPair q.dx (p.fromB _ q.U q.dx.symm),dropPair q.ay (p.fromB _ q.W q.dy.symm),
      p.db.pass _⟩

lemma finish : False := by
  have h := p.h
  have ha : v A {c,r} ≤ v A {t} := by
    rcases le_total (v B {s}) (v B {t}) with e|e
    · exact p.cross h e p.topS (Or.inl p.swap.force)
    exact p.cross h.turn e le_rfl (p.extra e)
  apply p.no
  exact triple4 p.f.third (permuteB h).back.exchange
    ⟨keepSecond h.ad h.dx ((p.fromC _ h.R).2.trans p.force),
      keepSecond h.ad h.dx ((p.fromC _ h.W).2.trans p.force),keepSecond h.ad h.dx p.force⟩
    ⟨dropTriple h.ad h.ax ha,single _ (p.ha _ h.ay.symm).1,single _ (p.ha _ h.ab.symm).1⟩
    ⟨dropTriple h.ad h.ax p.crBound,single _ (p.hb _ h.ac.symm).1,single _ (p.hb _ h.ab.symm).1⟩
    ⟨dropTriple h.ad h.ax p.crLow,p.db.pass _,p.db.pass _⟩

end Split
end EfAlt

open EfRepeat Ef1SmallPairs Finset in
theorem ef1_four_one_alternative {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C D : Fin 4} {a b c : Fin (4+2)}
    (hs : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : ∀ z, z ≠ a → v A {z} ≤ v A ∅ ∧ v A {z} ≤ v A {a})
    (hb : ∀ z, z ≠ a → v B {z} ≤ v B ∅ ∧ v B {z} ≤ v B {a})
    (sa : ∀ z, z ≠ a → v A {z} ≤ v A {c}) (sb : ∀ z, z ≠ a → v B {z} ≤ v B {c})
    (hc : Wing (v C) b a) (db : Support (v D) b) (dc : Support (v D) c)
    (lo : ∀ z, Rest a b z → z ≠ c → v D {z} ≤ v D ∅) : Solution v := by
  obtain ⟨t,ht,pick⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v A) {a,b,c}
    (card_le_three.trans (by decide))
  obtain ⟨r,hr⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {t,a,b,c}
    (card_le_four.trans (by decide))
  obtain ⟨s,hz⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {r,t,a,b,c} card_le_five
  simp only [mem_insert,mem_singleton,not_or] at ht hr hz
  obtain ⟨eta,etb,etc0⟩ := ht
  obtain ⟨ert,era,erb,erc⟩ := hr
  obtain ⟨esr,est,esa,esb,esc⟩ := hz
  have h : Six a b t c r s :=
    ⟨hab,Ne.symm eta,he.1.symm,Ne.symm era,Ne.symm esa,Ne.symm etb,he.2.symm,Ne.symm erb,
      Ne.symm esb,etc0,Ne.symm ert,Ne.symm est,Ne.symm erc,Ne.symm esc,Ne.symm esr⟩
  by_contra no
  have p : EfAlt.Split v A B C D a b t c r s :=
    ⟨hs,h,ha,hb,sa,sb,hc,db,dc,lo,fun z hz e => pick z (by simp [hz.1,hz.2,e]),no⟩
  exact p.finish

namespace EfSparse
open EfRepeat EfRich EfCompl Ef1SmallPairs Finset
variable {v : Profile} {A B C D : Agent} {a b c d f : Item} {u : Val}

lemma apexOf (h : Lonely u a) : Apex u a := by
  obtain ⟨x,hx⟩ := EfRich.top u
  have e : x = a := Classical.byContradiction fun ne => h _ ne (Or.inr hx)
  subst x
  exact fun z za => ⟨le_of_not_ge (fun g => h z za (Or.inl g)),hx z⟩

lemma wingOf (h : Apex u a) : Wing u a b := fun z za _ => h z za

lemma belowOf (h : Apex u a) (n : Next u a b) : Below u a b :=
  fun z hz => ⟨(h z hz.1).1,(h z hz.1).2,n.2 z hz.1⟩

lemma nextOf (u : Val) (a : Item) : ∃ b, Next u a b := by
  obtain ⟨x,hx,g⟩ := Ef1SmallPairs.best (n:=4) le_rfl u {a} (by simp)
  exact ⟨x,by simpa using hx,fun z za => g _ (by simp [za])⟩

lemma otherMark (h : Limited u a b) (g : ¬ Lonely u a) : Eligible u b := by
  by_contra nb
  apply g
  intro z za
  by_cases e : z = b
  · subst z; exact nb
  exact h z ⟨za,e⟩

lemma marked (h : Limited u a b) (g : Eligible u b) : Wing u b a :=
  fun z zb za => ⟨blocked h _ ⟨za,zb⟩,EfAlt.supportAbove g (blocked h _ ⟨za,zb⟩)⟩

lemma room (e : Eligible u c) : Room u a b c :=
  e.imp id (fun g z _ _ => Or.inl (g z))

/-- A second choice outside the three marks gives room for two residual observers. -/
lemma outside (s : Four A B C D) (ha : Apex (v A) a) (hb : Apex (v B) a)
    (n : Next (v B) a f) (hc : Rest a f c) (hd : Rest a f d) (cd : c ≠ d)
    (pc : Room (v C) a f c) (pd : Eligible (v D) d)
    (g : v C ∅ ≤ v C {c} ∨ v C {f} ≤ v C ∅) : Solution v :=
  ef1_four_repeated_favorite s ⟨n.1.symm,hc.1.symm,hd.1.symm,hc.2.symm,hd.2.symm,cd⟩
    (wingOf ha) (wingOf hb) n.2 pc (room pd) (Or.inl ⟨g,covered pd f⟩)

lemma twoChoices (s : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : Apex (v A) a) (hb : Apex (v B) a)
    (pb : Eligible (v C) b) (pc : Eligible (v D) c) (no : ¬ Solution v) :
    Next (v B) a b ∨ Next (v B) a c := by
  obtain ⟨f,n⟩ := nextOf (v B) a
  by_cases eb : f = b
  · subst f; exact Or.inl n
  by_cases ec : f = c
  · subst f; exact Or.inr n
  exact (no (outside s ha hb n ⟨hab.symm,Ne.symm eb⟩ ⟨he.1,Ne.symm ec⟩ he.2.symm
    (room pb) pc (covered pb f))).elim

lemma threeChoices (s : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : Apex (v A) a) (hb : Apex (v B) a) (hc : Apex (v C) a)
    (pb : Eligible (v D) b) (pc : Eligible (v D) c) (no : ¬ Solution v) :
    Next (v B) a b ∨ Next (v B) a c := by
  obtain ⟨f,n⟩ := nextOf (v B) a
  by_cases eb : f = b
  · subst f; exact Or.inl n
  by_cases ec : f = c
  · subst f; exact Or.inr n
  obtain ⟨x,hx,g⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v C) {a,f} (card_le_two.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hx
  have r : Room (v C) a f x := roomOfTop (fun z hz => g _ (by simp [hz.1,hz.2]))
  exfalso
  apply no
  by_cases e : x = b
  · subst x
    exact outside s ha hb n hx ⟨he.1,Ne.symm ec⟩ he.2.symm r pc (Or.inr (hc _ n.1).1)
  exact outside s ha hb n hx ⟨hab.symm,Ne.symm eb⟩ e r pb (Or.inr (hc _ n.1).1)

lemma shared (s : Four A B C D) (he : Rest a b c)
    (ha : Apex (v A) a) (hb : Apex (v B) a) (hc : Apex (v C) a)
    (nb : Next (v B) a b) (nc : Next (v C) a b) (pc : Eligible (v D) c) : Solution v :=
  ef1_four_complementary_marks s nb.1.symm he (wingOf ha) (belowOf hb nb)
    (fun z _ za => ⟨(hc z za).1,nc.2 z za⟩) (Or.inr (hc _ nc.1).1) pc

lemma three (s : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : Apex (v A) a) (hb : Apex (v B) a) (hc : Apex (v C) a)
    (pb : Eligible (v D) b) (pc : Eligible (v D) c) : Solution v := by
  by_contra no
  have altR : Rest a c b := ⟨hab.symm,he.2.symm⟩
  have na := threeChoices s.front hab he hb ha hc pb pc no
  have nb := threeChoices s hab he ha hb hc pb pc no
  have nc := threeChoices s.middle hab he ha hc hb pb pc no
  apply no
  rcases nb with y|y <;> rcases nc with z|z
  · exact shared s he ha hb hc y z pc
  · rcases na with x|x
    · exact shared s.third he hc ha hb x y pc
    exact shared s.front altR hb ha hc x z pb
  · rcases na with x|x
    · exact shared s.front he hb ha hc x z pc
    exact shared s.third altR hc ha hb x y pb
  exact shared s altR ha hb hc y z pb

/-- When the second choice is b, place C first with mark b and leave A
as the complementary observer. This also covers C supporting both marks. -/
lemma pivot (s : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : Apex (v A) a) (hb : Apex (v B) a) (nb : Next (v B) a b)
    (hc : Wing (v C) b a) (hd : Eligible (v D) c) : Solution v :=
  ef1_four_complementary_marks s.third.middle hab.symm he.flip hc (belowOf hb nb).flip
    (wingOf ha) (Or.inl (ha _ hab.symm).1) hd

structure Scope (v : Profile) (D : Agent) (a b c : Item) : Prop where
  ab : a ≠ b
  he : Rest a b c
  pa : ∃ i, Eligible (v i) a
  pb : ∃ i, Eligible (v i) b
  dc : Eligible (v D) c
  lim : ∀ i, i ≠ D → Limited (v i) a b
  low : ∀ z, Rest a b z → z ≠ c → v D {z} ≤ v D ∅

namespace Scope
variable (p : Scope v D a b c)
include p

lemma flip : Scope v D b a c :=
  ⟨p.ab.symm,p.he.flip,p.pb,p.pa,p.dc,fun i hi => limitedFlip (p.lim i hi),
    fun z hz h => p.low z hz.flip h⟩

lemma two (s : Four A B C D) (ha : Apex (v A) a) (hb : Apex (v B) a)
    (pb : Eligible (v C) b) : Solution v := by
  have hc := marked (p.lim _ s.cd) pb
  by_contra no
  rcases twoChoices s p.ab p.he ha hb pb p.dc no with y|y
  · exact no (pivot s p.ab p.he ha hb y hc p.dc)
  rcases twoChoices s.front p.ab p.he hb ha pb p.dc no with x|x
  · exact no (pivot s.front p.ab p.he hb ha x hc p.dc)
  apply no
  by_cases db : Eligible (v D) b
  · exact ef1_four_one_alternative s p.ab p.he ha hb x.2 y.2 hc db p.dc p.low
  have hd : Wing (v D) c a := by
    intro z zc za
    have h : v D {z} ≤ v D ∅ := by
      by_cases e : z = b
      · subst z; exact le_of_not_ge (fun g => db (Or.inl g))
      exact p.low z ⟨za,e⟩ zc
    exact ⟨h,EfAlt.supportAbove p.dc h⟩
  exact pivot s.back p.he.1.symm ⟨p.ab.symm,p.he.2.symm⟩ ha hb y hd pb

lemma repeated (s : Four A B C D) (ha : Lonely (v A) a) (hb : Lonely (v B) a) :
    Solution v := by
  by_cases hc : Lonely (v C) a
  · have db : Eligible (v D) b := by
      obtain ⟨i,hi⟩ := p.pb
      rcases allFour s i with e|e|e|e <;> subst i
      · exact (ha _ p.ab.symm hi).elim
      · exact (hb _ p.ab.symm hi).elim
      · exact (hc _ p.ab.symm hi).elim
      exact hi
    exact three s p.ab p.he (apexOf ha) (apexOf hb) (apexOf hc) db p.dc
  exact p.two s (apexOf ha) (apexOf hb) (otherMark (p.lim _ s.cd) hc)

lemma one (s : Four A B C D) (ha : Lonely (v A) a) : Solution v := by
  by_cases hb : Lonely (v B) a
  · exact p.repeated s ha hb
  by_cases hc : Lonely (v C) a
  · exact p.repeated s.middle ha hc
  have eb := p.lim _ s.bd
  have ec := p.lim _ s.cd
  have h := apexOf ha
  by_cases ub : Below (v B) a b
  · exact ef1_four_complementary_marks s.third.middle p.ab.symm p.he.flip
      (marked ec (otherMark ec hc)) ub.flip (wingOf h) (Or.inl (h _ p.ab.symm).1) p.dc
  by_cases uc : Below (v C) a b
  · exact ef1_four_complementary_marks s.cycle p.ab.symm p.he.flip
      (marked eb (otherMark eb hb)) uc.flip (wingOf h) (Or.inl (h _ p.ab.symm).1) p.dc
  exact p.flip.repeated s.cycle ((alt eb ub).resolve_left hb) ((alt ec uc).resolve_left hc)

lemma side (s : Four A B C D) (h : ¬ Below (v A) a b) : Solution v :=
  (alt (p.lim _ s.ad) h).elim (p.one s) (p.flip.one s)

lemma run (s : Four A B C D) : Solution v := by
  by_cases ha : Below (v A) a b
  · by_cases hb : Below (v B) a b
    · by_cases hc : Below (v C) a b
      · apply ef1_four_common_pair (A:=A) (B:=B) (C:=C) (K:=D)
          ⟨s.ab,s.ac,s.ad,s.bc,s.bd,s.cd⟩ p.ab
        intro i hi z za zb
        rcases allFour s i with e|e|e|e <;> subst i
        · exact ha z ⟨za,zb⟩
        · exact hb z ⟨za,zb⟩
        · exact hc z ⟨za,zb⟩
        exact (hi rfl).elim
      exact p.side s.third hc
    exact p.side s.front hb
  exact p.side s ha

end Scope
end EfSparse

open EfSparse EfRepeat EfRich Ef1SmallPairs in
theorem ef1_four_single_supporter {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {D : Fin 4} {a b c : Fin (4+2)}
    (hab : a ≠ b) (he : Rest a b c)
    (pa : ∃ i, Eligible (v i) a) (pb : ∃ i, Eligible (v i) b)
    (dc : Eligible (v D) c)
    (lim : ∀ i, i ≠ D → Limited (v i) a b)
    (lo : ∀ z, Rest a b z → z ≠ c → v D {z} ≤ v D ∅) : Solution v := by
  obtain ⟨A,B,C,ab,ac,ad,bc,bd,cd⟩ :=
    (show ∀ d : Fin 4, ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ d ∧
      j ≠ k ∧ j ≠ d ∧ k ≠ d by decide +kernel) D
  have p : Scope v D a b c := ⟨hab,he,pa,pb,dc,lim,lo⟩
  exact p.run (A:=A) (B:=B) (C:=C) ⟨ab,ac,ad,bc,bd,cd⟩

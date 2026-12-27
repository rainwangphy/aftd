import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_complementary_marks

Topic: fair_division   Node: 2dcb00779e62

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

For four agents and six items suppose A, B and C put all singletons outside two specified marks a,b weakly below empty. A ranks a above all those residual singletons, B ranks both marks above them, C ranks b above them, with ties allowed. C values at least one mark weakly below empty. If D has a residual singleton worth at least empty or tied for best, a complete allocation exists with one deletion total per comparison.
-/

namespace EfCompl
open EfRepeat Ef1SmallPairs Finset

variable {v : Profile} {A B C D : Agent} {a b c r x y : Item} {f : Val}

lemma roomOfTop (h : ∀ z, Rest a b z → f {z} ≤ f {c}) : Room f a b c :=
  .inr fun z za zb => .inl (h z ⟨za,zb⟩)

lemma covered (h : Support f c) (z : Item) : f ∅ ≤ f {c} ∨ f {z} ≤ f ∅ := by
  rcases le_total (f ∅) (f {c}) with e|e
  · exact .inl e
  exact Or.imp id (fun g => (g z).trans e) h

lemma carry (s : Four A B C D) (t : Six a b r c x y) (no : ¬ Solution v)
    (ha : ∀ z, z ≠ a → z ≠ b → v A {z} ≤ v A {a})
    (hb : v B {c} ≤ v B ∅)
    (hx : v A {b,y} ≤ v A {a}) (hy : v B {b,y} ≤ v B {x})
    (hi : ∀ z, Rest a b z → v C {z} ≤ v C {c})
    (hj : ∀ z, Rest a b z → v D {z} ≤ v D {c})
    {M : ℝ} (hr : v C {r} ≤ M) (he : v C {x} ≤ M)
    (hp : ∀ z, Rest a b z → v C {z} ≤ M ∨ v C {z} ≤ v C {b}) :
    v C {b,y} ≤ M ∧ v D {b,y} ≤ v D {c} := by
  constructor
  · apply le_of_not_ge
    intro h
    apply no
    exact stealPick s t ha hx hb hy
      (fun z za zb => (hp z ⟨za,zb⟩).elim (fun e => Or.inl (e.trans h)) (own t.by'))
      (hr.trans h) (he.trans h) (hj _ t.R) (hj _ t.U) (hj _ t.W)
  apply le_of_not_ge
  intro h
  apply no
  exact stealPick s.back t ha hx hb hy
    (fun z za zb => Or.inl ((hj z ⟨za,zb⟩).trans h))
    ((hj _ t.R).trans h) ((hj _ t.U).trans h) (hi _ t.R) (hi _ t.U) (hi _ t.W)

lemma floorAx (s : Four A B C D) (t : Six a b r c x y) (no : ¬ Solution v)
    (ha : Wing (v A) a b) (hb : Wing (v B) a b) (hd : Support (v D) c)
    (hc : v C ∅ ≤ v C {b,a,x}) (hy : v B {a,x} ≤ v B {y})
    (hdx : v D {a,x} ≤ v D {c}) : v A {r} ≤ v A {a,x} := by
  apply le_of_not_ge
  intro h
  apply no
  exact triple4 s.third t.front.back.exchange
    ⟨dropSingle _ hc,dropSingle _ hc,dropSingle _ hc⟩
    ⟨dropTriple t.ab.symm t.bx h,single r (ha y t.ay.symm t.by'.symm).1,
      single r (ha c t.ad.symm t.bd.symm).1⟩
    ⟨dropTriple t.ab.symm t.bx hy,single y (hb r t.ac.symm t.bc.symm).1,
      single y (hb c t.ad.symm t.bd.symm).1⟩
    ⟨dropTriple t.ab.symm t.bx hdx,hd.pass r,hd.pass y⟩

structure Clash (v : Profile) (A B C D : Agent) (a b r c x y : Item) : Prop where
  s : Four A B C D
  t : Six a b r c x y
  ha : Wing (v A) a b
  hb : Below (v B) a b
  hc : Wing (v C) b a
  hd : Support (v D) c
  ca : v C {a} ≤ v C ∅
  hi : ∀ z, Rest a b z → v C {z} ≤ v C {c}
  hj : ∀ z, Rest a b z → v D {z} ≤ v D {c}
  hr : Pick (v C) a b c r
  no : ¬ Solution v

namespace Clash
variable (p : Clash v A B C D a b r c x y)
include p

lemma swap : Clash v A B C D a b r c y x :=
  ⟨p.s,p.t.back,p.ha,p.hb,p.hc,p.hd,p.ca,p.hi,p.hj,p.hr,p.no⟩

lemma wingB : Wing (v B) a b :=
  fun z za zb => ⟨(p.hb z ⟨za,zb⟩).1,(p.hb z ⟨za,zb⟩).2.1⟩

lemma rankB (z : Item) (za : z ≠ a) : v B {z} ≤ v B {b} := by
  by_cases e : z = b
  · rw [e]
  exact (p.hb _ ⟨za,e⟩).2.2

lemma markC : Fine (v C) {r} {a,x} {b,y} {c} :=
  ⟨dropPair p.t.ax (p.hr _ p.t.U p.t.dx.symm),dropPair p.t.by' (p.hr _ p.t.W p.t.dy.symm),
    single _ (p.hc c p.t.bd.symm p.t.ad.symm).1⟩

lemma markD : Fine (v D) {c} {a,x} {b,y} {r} :=
  ⟨dropPair p.t.ax (p.hj _ p.t.U),dropPair p.t.by' (p.hj _ p.t.W),p.hd.pass _⟩

lemma lower (h : v A {b,y} ≤ v A {a}) :
    v B {b} ≤ v B {a,x} ∧ v B {b,y} ≤ v B {x} ∧
      v C {b,y} ≤ v C {r} ∧ v D {b,y} ≤ v D {c} := by
  have t := p.t
  have bad : ¬ Pass (v B) {b,y} {a,x} := by
    intro g
    apply p.no
    exact pairs4 p.s t
      ⟨own t.ax h,own t.ax (p.ha r t.ac.symm t.bc.symm).2,own t.ax (p.ha c t.ad.symm t.bd.symm).2⟩
      ⟨g,own t.by' (p.hb _ t.R).2.2,own t.by' (p.hb _ t.X).2.2⟩ p.markC p.markD
  have k := reject t bad
  exact ⟨k.1.le,k.2.le,carry p.s t p.no (fun z za zb => (p.ha z za zb).2)
    (p.hb _ t.X).1 h k.2.le p.hi p.hj le_rfl (p.hr _ t.U t.dx.symm)
    (fun z hz => .inr (p.hc z hz.2 hz.1).2)⟩

lemma upper (h : v A {a} ≤ v A {b,y}) :
    v A {a,x} ≤ v A {y} ∧ v B {a,x} ≤ v B {y} ∧
      v C {a,x} ≤ v C {c} ∧ v D {a,x} ≤ v D {c} := by
  have t := p.t
  have bad : ¬ Pass (v B) {a,x} {b,y} := by
    intro g
    apply p.no
    exact pairs4 p.s.front t
      ⟨g,own t.ax (p.hb _ t.R).2.1,own t.ax (p.hb _ t.X).2.1⟩
      ⟨dropFirst t.ax h,Or.inl ((p.ha r t.ac.symm t.bc.symm).2.trans h),
        Or.inl ((p.ha c t.ad.symm t.bd.symm).2.trans h)⟩ p.markC p.markD
  have k := reject t.front.back bad
  have hA : v A {a,x} ≤ v A {y} := by
    apply le_of_not_ge
    intro g
    apply p.no
    exact pairs4 p.s t
      ⟨dropPair t.by' g,own t.ax (p.ha r t.ac.symm t.bc.symm).2,
        own t.ax (p.ha c t.ad.symm t.bd.symm).2⟩
      ⟨dropFirst t.ax k.1.le,Or.inl ((p.hb _ t.R).2.1.trans k.1.le),
        Or.inl ((p.hb _ t.X).2.1.trans k.1.le)⟩ p.markC p.markD
  have hB : v B {a,x} ≤ v B {b} := le_of_not_ge (fun g => bad (dropFirst t.by' g))
  exact ⟨hA,k.2.le,carry p.s.front t.front.back p.no
    (fun z _ za => p.rankB z za) (p.ha c t.ad.symm t.bd.symm).1 hB hA
    (fun z hz => p.hi z hz.flip) (fun z hz => p.hj z hz.flip)
    (p.hi _ t.R) (p.hi _ t.W) (fun z hz => .inl (p.hi z hz.flip))⟩

lemma bothLow (hx : v A {b,x} ≤ v A {a}) (hy : v A {b,y} ≤ v A {a}) : False := by
  have t := p.t
  obtain ⟨_,hby,marks⟩ := p.lower hy
  have hay := (p.swap.lower hx).1
  apply p.no
  rcases le_total (v A ∅) (v A {a,b,y}) with h|h
  · exact finish p.s t p.markC.2.2 p.markD.2.2
      (.inl (p.hr _ t.U t.dx.symm)) (.inl (p.hj _ t.U)) marks
      (fun z _ _ => dropSingle z h) (fun z h' g _ => (p.hb z ⟨h',g⟩).1)
      (dropTriple t.ab t.ay hby)
  exact finish p.s.front t p.markC.2.2 p.markD.2.2
    (.inl (p.hr _ t.U t.dx.symm)) (.inl (p.hj _ t.U)) marks
    (fun z h' _ => keepSecond t.ab t.by' ((p.rankB z h').trans hay))
    (fun z h' g _ => (p.ha z h' g).1) (single x h)

lemma mixed (hx : v A {a} ≤ v A {b,x}) (hy : v A {b,y} ≤ v A {a}) : False := by
  have t := p.t
  obtain ⟨_,hby,marks⟩ := p.lower hy
  apply p.no
  refine finish p.s t.front.rotate p.markC.2.2 p.markD.2.2 (single r p.ca) (p.hd.pass a)
    marks ?_ (fun z _ g hz => (p.hb z ⟨hz,g⟩).1)
    (dropTriple t.bx.symm t.xy (hby.trans (p.hb _ t.U).2.1))
  intro z _ hz
  apply keepLast t.xy t.by'
  by_cases e : z = a
  · rw [e]; exact hx
  exact (p.ha z e hz).2.trans hx

lemma bothHigh (hx : v A {a} ≤ v A {b,x}) (hy : v A {a} ≤ v A {b,y}) : False := by
  have t := p.t
  obtain ⟨hA,hB,hC,hD⟩ := p.upper hy
  have pos : v C ∅ ≤ v C {b,a,x} := by
    apply le_of_not_ge
    intro h
    apply p.no
    have can (z : Item) (hz : Rest a b z) : Pass (v A) {b,a,x} {z} :=
      keepSecond t.ab.symm t.ax ((p.ha z hz.1 hz.2).2.trans hx)
    exact triple4 p.s t.front.back
      ⟨can _ t.W,can _ t.R,can _ t.X⟩
      ⟨dropTriple t.ab.symm t.bx hB,single y (p.hb _ t.R).1,single y (p.hb _ t.X).1⟩
      ⟨single r h,.inl (p.hr _ t.W t.dy.symm),p.markC.2.2⟩
      ⟨dropTriple t.ab.symm t.bx hD,p.hd.pass y,p.hd.pass r⟩
  have h1 := floorAx p.s t p.no p.ha p.wingB p.hd pos hB hD
  have h2 := floorAx p.s.front t p.no p.wingB p.ha p.hd pos hA hD
  apply p.no
  exact pairs4 p.s.cycle t.turn
    ⟨dropPair t.bc h2,own t.ax (p.hb _ t.W).2.1,own t.ax (p.hb _ t.X).2.1⟩
    ⟨own t.bc (hC.trans (p.hc c t.bd.symm t.ad.symm).2),
      own t.bc (p.hc y t.by'.symm t.ay.symm).2,own t.bc (p.hc c t.bd.symm t.ad.symm).2⟩
    ⟨.inl hA,dropPair t.bc (h1.trans hA),single y (p.ha c t.ad.symm t.bd.symm).1⟩
    ⟨dropPair t.ax (p.hj _ t.U),dropPair t.bc (p.hj _ t.R),p.hd.pass y⟩

lemma impossible : False := by
  rcases le_total (v A {a}) (v A {b,x}) with hx|hx <;>
    rcases le_total (v A {a}) (v A {b,y}) with hy|hy
  · exact p.bothHigh hx hy
  · exact p.mixed hx hy
  · exact p.swap.mixed hy hx
  exact p.bothLow hx hy

end Clash
end EfCompl

open EfRepeat EfCompl Ef1SmallPairs Finset in
theorem ef1_four_complementary_marks {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C D : Fin 4} {a b c : Fin (4+2)}
    (hs : Four A B C D) (hab : a ≠ b) (he : Rest a b c)
    (ha : Wing (v A) a b) (hb : Below (v B) a b) (hc : Wing (v C) b a)
    (hm : v C {a} ≤ v C ∅ ∨ v C {b} ≤ v C ∅)
    (hd : Support (v D) c) : Solution v := by
  obtain ⟨d,hout,hmax⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v D) {a,b}
    (card_le_two.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨eda,edb⟩ := hout
  have topD (z : Item) (hz : Rest a b z) : v D {z} ≤ v D {d} :=
    hmax z (by simp [hz.1,hz.2])
  have good := hd.up (topD _ he)
  obtain ⟨r,hr,hpick⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v C) {d,a,b}
    (card_le_three.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hr
  obtain ⟨erd,era,erb⟩ := hr
  have pickR : Pick (v C) a b d r := fun z hz h => hpick z (by simp [h,hz.1,hz.2])
  by_contra no
  have hfail : ¬ Room (v C) a b r := by
    intro q
    apply no
    refine ef1_four_repeated_favorite hs ⟨hab,(Ne.symm era),(Ne.symm eda),(Ne.symm erb),(Ne.symm edb),erd⟩ ha
      (fun z za zb => ⟨(hb _ ⟨za,zb⟩).1,(hb _ ⟨za,zb⟩).2.1⟩) ?_ q (roomOfTop topD) ?_
    · intro z hz
      by_cases e : z = b
      · rw [e]
      exact (hb z ⟨hz,e⟩).2.2
    rcases hm with g|g
    · exact .inr ⟨.inr g,covered good a⟩
    exact .inl ⟨.inr g,covered good b⟩
  have ca : v C {a} ≤ v C ∅ := by
    apply le_of_not_ge
    intro g
    apply hfail
    right
    intro z za zb
    have h := hc z zb za
    exact .inr ⟨h.1,h.1.trans g,h.2⟩
  have hrd : v C {r} ≤ v C {d} := by
    apply le_of_not_ge
    intro g
    apply hfail
    apply roomOfTop
    intro z hz
    by_cases e : z = d
    · rw [e]; exact g
    exact pickR z hz e
  have topC (z : Item) (hz : Rest a b z) : v C {z} ≤ v C {d} := by
    by_cases e : z = d
    · rw [e]
    exact (pickR z hz e).trans hrd
  obtain ⟨x,hx⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {r,d,a,b}
    (card_le_four.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hx
  obtain ⟨exr,exd,exa,exb⟩ := hx
  obtain ⟨y,hy⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {x,r,d,a,b} card_le_five
  simp only [mem_insert,mem_singleton,not_or] at hy
  obtain ⟨eyx,eyr,eyd,eya,eyb⟩ := hy
  have t : Six a b r d x y := ⟨hab,(Ne.symm era),(Ne.symm eda),(Ne.symm exa),(Ne.symm eya),(Ne.symm erb),
    (Ne.symm edb),(Ne.symm exb),(Ne.symm eyb),erd,(Ne.symm exr),(Ne.symm eyr),(Ne.symm exd),(Ne.symm eyd),(Ne.symm eyx)⟩
  have p : EfCompl.Clash v A B C D a b r d x y :=
    ⟨hs,t,ha,hb,hc,good,ca,topC,topD,pickR,no⟩
  exact p.impossible

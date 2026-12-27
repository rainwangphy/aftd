import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.GameTheoryEconomics.Game

/-!
# ef1_four_common_pair

Topic: fair_division   Node: 7cbc3b4be5a3

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

With four agents and six items, suppose three of the agents have the same two best singleton items, allowing ties. For each of those three agents all four other singletons are weakly below empty. The fourth agent is unrestricted. There is a complete EF1 allocation with one deletion total per comparison.
-/

namespace EfRepeat
open Ef1SmallPairs Finset
variable {A B C K : Agent} {a b r x u w : Item} {v : Profile} {f : Val}

lemma Four.third (s : Four A B C K) : Four C A B K := s.middle.front
lemma Four.cycle (s : Four A B C K) : Four B C A K := s.front.middle
lemma Four.reserve (s : Four A B C K) : Four A K B C := s.back.middle
lemma Four.last (s : Four A B C K) : Four K C A B := s.reserve.front.back.middle

lemma Six.turn (t : Six a b r x u w) : Six a b w x u r :=
  t.exchange.back.exchange

lemma Six.lastPair (t : Six a b r x u w) : Six a x u r b w :=
  ⟨t.ad,t.ax,t.ac,t.ab,t.ay,t.dx,t.cd.symm,t.bd.symm,t.dy,t.cx.symm,
    t.bx.symm,t.xy,t.bc.symm,t.cy,t.by'⟩

def Rest (a b z : Item) := z ≠ a ∧ z ≠ b

lemma Rest.flip {z : Item} (h : Rest a b z) : Rest b a z := ⟨h.2,h.1⟩
lemma Six.R (t : Six a b r x u w) : Rest a b r := ⟨t.ac.symm,t.bc.symm⟩
lemma Six.X (t : Six a b r x u w) : Rest a b x := ⟨t.ad.symm,t.bd.symm⟩
lemma Six.U (t : Six a b r x u w) : Rest a b u := ⟨t.ax.symm,t.bx.symm⟩
lemma Six.W (t : Six a b r x u w) : Rest a b w := ⟨t.ay.symm,t.by'.symm⟩

def Pick (f : Val) (a b x r : Item) :=
  ∀ z, Rest a b z → z ≠ x → f {z} ≤ f {r}

lemma Pick.flip (h : Pick f a b x r) : Pick f b a x r :=
  fun z hz ne => h z hz.flip ne

def Below (f : Val) (a b : Item) :=
  ∀ z, Rest a b z → f {z} ≤ f ∅ ∧ f {z} ≤ f {a} ∧ f {z} ≤ f {b}

lemma Below.flip (h : Below f a b) : Below f b a :=
  fun z hz => ⟨(h z hz.flip).1,(h z hz.flip).2.2,(h z hz.flip).2.1⟩

structure Game (v : Profile) (A B C K : Agent) (a b r x u w : Item) : Prop where
  s : Four A B C K
  t : Six a b r x u w
  left : Below (v A) a b
  mid : Below (v B) a b
  right : Below (v C) a b
  best : ∀ z, Rest a b z → v K {z} ≤ v K {x}
  no : ¬ Solution v

namespace Game
variable (p : Game v A B C K a b r x u w)
include p

lemma front : Game v B A C K a b r x u w :=
  ⟨p.s.front,p.t,p.mid,p.left,p.right,p.best,p.no⟩

lemma middle : Game v A C B K a b r x u w :=
  ⟨p.s.middle,p.t,p.left,p.right,p.mid,p.best,p.no⟩

lemma third : Game v C A B K a b r x u w := p.middle.front

lemma cycle : Game v B C A K a b r x u w := p.front.middle

lemma flip : Game v A B C K b a r x u w :=
  ⟨p.s,p.t.front,p.left.flip,p.mid.flip,p.right.flip,fun z h => p.best z h.flip,p.no⟩

lemma swap : Game v A B C K a b r x w u :=
  ⟨p.s,p.t.back,p.left,p.mid,p.right,p.best,p.no⟩

lemma changeMark : Game v A B C K a b u x r w :=
  ⟨p.s,p.t.exchange,p.left,p.mid,p.right,p.best,p.no⟩

lemma turn : Game v A B C K a b w x u r := p.changeMark.swap.changeMark

lemma pick (i : Agent) :
    Pick (v i) a b x r ∨ Pick (v i) a b x u ∨ Pick (v i) a b x w := by
  obtain ⟨z,hz,hh⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v i) {a,b,x}
    (Finset.card_le_three.trans (by decide))
  have hp : Pick (v i) a b x z := by
    intro t ht htx
    exact hh t (by simp [ht.1,ht.2,htx])
  simp only [mem_insert,mem_singleton,not_or] at hz
  rcases p.t.all z with h|h|h|h|h|h
  · exact (hz.1 h).elim
  · exact (hz.2.1 h).elim
  · exact Or.inl (h ▸ hp)
  · exact (hz.2.2 h).elim
  · exact Or.inr (Or.inl (h ▸ hp))
  exact Or.inr (Or.inr (h ▸ hp))

end Game

def Win (f : Val) (a b u w : Item) : Prop :=
  f {b} < f {a,u} ∧ f {b,w} < f {u}

def Sweep (v : Profile) (A B C : Agent) (a b u w : Item) : Prop :=
  Win (v A) a b u w ∧ Win (v B) a b u w ∧ Win (v C) a b u w

lemma reject (t : Six a b r x u w)
    (h : ¬ Pass f {b,w} {a,u}) : Win f a b u w :=
  ⟨lt_of_not_ge (fun g => h (own t.by' g)),lt_of_not_ge (fun g => h (dropPair t.ax g))⟩

namespace Game
variable (p : Game v A B C K a b r x u w)
include p

lemma forbidden (hc : Pick (v C) a b x r) (ha : Pass (v A) {a,u} {b,w})
    (hb : Pass (v B) {b,w} {a,u}) : False := by
  have t := p.t
  apply p.no
  exact pairs4 p.s t
    ⟨ha,own t.ax (p.left _ t.R).2.1,own t.ax (p.left _ t.X).2.1⟩
    ⟨hb,own t.by' (p.mid _ t.R).2.2,own t.by' (p.mid _ t.X).2.2⟩
    ⟨dropPair t.ax (hc u t.U t.dx.symm),dropPair t.by' (hc w t.W t.dy.symm),
      single r (p.right _ t.X).1⟩
    ⟨dropPair t.ax (p.best _ t.U),dropPair t.by' (p.best _ t.W),Or.inl (p.best _ t.R)⟩

lemma comparePairs (hc : Pick (v C) a b x r) :
    (Win (v A) a b u w ∧ Win (v B) a b u w) ∨
    (Win (v A) b a w u ∧ Win (v B) b a w u) := by
  rcases le_total (v A {b,w}) (v A {a,u}) with h|h
  · have hb := p.forbidden hc (Or.inl h)
    have hB := reject p.t hb
    have ha := p.front.forbidden hc (dropFirst p.t.by' hB.1.le)
    exact Or.inl ⟨reject p.t ha,hB⟩
  have hb : ¬ Pass (v B) {a,u} {b,w} := fun hh => p.front.forbidden hc hh (Or.inl h)
  have hB := reject p.t.front.back hb
  have ha : ¬ Pass (v A) {a,u} {b,w} := fun hh => p.forbidden hc hh (dropFirst p.t.ax hB.1.le)
  exact Or.inr ⟨reject p.t.front.back ha,hB⟩

lemma repeatedSplit (ha : Pick (v A) a b x r) (hb : Pick (v B) a b x r) :
    Sweep v A B C a b u w ∨ Sweep v A B C b a w u := by
  rcases p.middle.comparePairs hb with h|h <;> rcases p.cycle.comparePairs ha with g|g
  · exact Or.inl ⟨h.1,g.1,g.2⟩
  · exact (h.2.1.not_ge (g.2.2.le.trans (p.right _ p.t.W).2.2)).elim
  · exact (g.2.1.not_ge (h.2.2.le.trans (p.right _ p.t.W).2.2)).elim
  exact Or.inr ⟨h.1,g.1,g.2⟩

end Game

lemma serial {p q t : Item} (s : Four A B C K) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hA : v A {p,q} ≤ v A ∅) (hB : v B {p,q} ≤ v B ∅)
    (hC : v C {p,q} ≤ v C {t})
    (hr : ∀ z, z ≠ p → z ≠ q → z ≠ t →
      v A {z} ≤ v A ∅ ∧ v B {z} ≤ v B ∅ ∧ v C {z} ≤ v C {t} ∧ v K {z} ≤ v K {p,q}) :
    Solution v := by
  obtain ⟨i,hi,hAI⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v A) {p,q,t}
    (Finset.card_le_three.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hi
  obtain ⟨eip,eiq,eit⟩ := hi
  obtain ⟨j,hj,hBJ⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v B) {i,p,q,t}
    (Finset.card_le_four.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hj
  obtain ⟨eji,ejp,ejq,ejt⟩ := hj
  obtain ⟨k,hk⟩ := fresh (n:=4) le_rfl {j,i,p,q,t}
    Finset.card_le_five
  simp only [mem_insert,mem_singleton,not_or] at hk
  obtain ⟨ekj,eki,ekp,ekq,ekt⟩ := hk
  have ti : Six p t i j q k :=
    ⟨hpt,(Ne.symm eip),(Ne.symm ejp),hpq,(Ne.symm ekp),(Ne.symm eit),(Ne.symm ejt),(Ne.symm hqt),(Ne.symm ekt),(Ne.symm eji),
      eiq,(Ne.symm eki),ejq,(Ne.symm ekj),(Ne.symm ekq)⟩
  have hi' := hr i eip eiq eit
  have hj' := hr j ejp ejq ejt
  have hk' := hr k ekp ekq ekt
  have hki := hAI k (by simp [ekp,ekq,ekt])
  have hkj := hBJ k (by simp [eki,ekp,ekq,ekt])
  exact pairs4 s.last ti
    ⟨dropPair (Ne.symm ekt) hk'.2.2.2,Or.inl hi'.2.2.2,Or.inl hj'.2.2.2⟩
    ⟨own (Ne.symm ekt) hC,own (Ne.symm ekt) hi'.2.2.1,own (Ne.symm ekt) hj'.2.2.1⟩
    ⟨single i hA,dropPair (Ne.symm ekt) hki,single i hj'.1⟩
    ⟨single j hB,dropPair (Ne.symm ekt) hkj,single j hi'.2.1⟩

lemma dropLast {Q : Bag} (e : a ≠ w) (d : b ≠ w) (h : f {a,b} ≤ f Q) :
    Pass f Q {a,b,w} :=
  Or.inr (Or.inr ⟨w,by simp,by rw [erase_insert_of_ne e,erase_insert_of_ne d]; simpa using h⟩)

lemma keepAB {Q : Bag} (e : a ≠ w) (d : b ≠ w) (h : f Q ≤ f {a,b}) :
    Pass f {a,b,w} Q :=
  Or.inr (Or.inl ⟨w,by simp,by rw [erase_insert_of_ne e,erase_insert_of_ne d]; simpa using h⟩)

namespace Game
variable (p : Game v A B C K a b r x u w)
include p

lemma shadow (hA : v A {b,w} ≤ v A ∅) (hB : v B {b,w} ≤ v B ∅)
    (hC : v C {b,w} ≤ v C {a}) : v K {b,w} ≤ v K {x} := by
  apply le_of_not_ge
  intro h
  apply p.no
  refine serial p.s p.t.by' p.t.ab.symm p.t.ay.symm hA hB hC ?_
  intro z zb _ za
  have hz : Rest a b z := ⟨za,zb⟩
  exact ⟨(p.left _ hz).1,(p.mid _ hz).1,(p.right _ hz).2.1,(p.best _ hz).trans h⟩

lemma triple (ha : ∀ z, Rest a b z → Pass (v A) {a,b,w} {z})
    (hb : Pass (v B) {u} {a,b,w}) (hc : Pass (v C) {r} {a,b,w})
    (hk : Pass (v K) {x} {a,b,w}) : False := by
  have t := p.t
  apply p.no
  exact triple4 p.s t
    ⟨ha _ t.U,ha _ t.R,ha _ t.X⟩
    ⟨hb,single u (p.mid _ t.R).1,single u (p.mid _ t.X).1⟩
    ⟨hc,single r (p.right _ t.U).1,single r (p.right _ t.X).1⟩
    ⟨hk,Or.inl (p.best _ t.U),Or.inl (p.best _ t.R)⟩

lemma closeFirst (ha : v A {b} ≤ v A {a,w})
    (hb : v B {b,w} ≤ v B {u}) (hc : v C {b,w} ≤ v C {r}) (hk : v K {b,w} ≤ v K {x}) :
    False :=
  p.triple (fun z h => keepSecond p.t.ab p.t.by' ((p.left z h).2.2.trans ha))
    (dropTriple p.t.ab p.t.ay hb) (dropTriple p.t.ab p.t.ay hc) (dropTriple p.t.ab p.t.ay hk)

lemma closeLast (ha : v A {b} ≤ v A {a,w})
    (hb : v B {a,b} ≤ v B {u}) (hc : v C {a,b} ≤ v C {r}) (hk : v K {a,b} ≤ v K {x}) :
    False :=
  p.triple (fun z h => keepSecond p.t.ab p.t.by' ((p.left z h).2.2.trans ha))
    (dropLast p.t.ay p.t.by' hb) (dropLast p.t.ay p.t.by' hc) (dropLast p.t.ay p.t.by' hk)

lemma threeWins (ha : Pick (v A) a b x u) (hb : Pick (v B) a b x w)
    (hc : Pick (v C) a b x r) (z : Win (v A) a b u w ∧ Win (v B) a b u w) : False := by
  have t := p.t
  have g1 := (p.cycle.changeMark.comparePairs ha).resolve_right (by
    intro h
    exact h.1.1.not_ge (z.2.2.le.trans (p.mid _ t.U).2.1))
  have g2 := (p.middle.swap.changeMark.comparePairs hb).resolve_right (by
    intro h
    exact g1.2.1.not_ge (h.2.2.le.trans (p.right _ t.U).2.2))
  have g3 := (p.swap.comparePairs hc).resolve_right (by
    intro h
    exact h.1.1.not_ge (g2.1.2.le.trans (p.left _ t.R).2.1))
  have hk := p.shadow (z.1.2.le.trans (p.left _ t.U).1) (z.2.2.le.trans (p.mid _ t.U).1)
    (g1.2.2.le.trans (p.right _ t.R).2.1)
  exact p.front.closeFirst g3.2.1.le z.1.2.le g1.2.2.le hk

lemma distinctMarks (ha : Pick (v A) a b x u) (hb : Pick (v B) a b x w)
    (hc : Pick (v C) a b x r) : False := by
  rcases p.comparePairs hc with h|h
  · exact p.threeWins ha hb hc h
  exact p.front.flip.swap.threeWins hb.flip ha.flip hc.flip h.symm

lemma uniformWins (hb : Pick (v B) a b x r)
    (z : Sweep v A B C a b u w) (y : Sweep v A B C a b w u) : False := by
  have hk := p.swap.shadow (y.1.2.le.trans (p.left _ p.t.W).1)
    (y.2.1.2.le.trans (p.mid _ p.t.W).1) (y.2.2.2.le.trans (p.right _ p.t.W).2.1)
  exact p.third.swap.closeFirst z.2.2.1.le y.1.2.le
    (y.2.1.2.le.trans (hb _ p.t.W p.t.dy.symm)) hk

lemma excludeW (hc : Pick (v C) a b x w)
    (z : Sweep v A B C a b u w) (y : Sweep v A B C b a u w) : False := by
  have t := p.t
  have g := (p.turn.comparePairs hc).resolve_right (by
    intro h
    exact z.1.1.not_ge (h.1.2.le.trans (p.left _ t.R).2.2))
  apply p.no
  exact pairs4 p.s.middle t.exchange.back
    ⟨own t.ay (g.1.2.le.trans (p.left _ t.U).2.1),
      own t.ay (p.left _ t.U).2.1,own t.ay (p.left _ t.X).2.1⟩
    ⟨own t.bc (y.2.2.2.le.trans (p.right _ t.U).2.2),
      own t.bc (p.right _ t.U).2.2,own t.bc (p.right _ t.X).2.2⟩
    ⟨Or.inl y.2.1.2.le,Or.inl g.2.2.le,single u (p.mid _ t.X).1⟩
    ⟨dropPair t.ay (p.best _ t.W),dropPair t.bc (p.best _ t.R),Or.inl (p.best _ t.U)⟩

lemma diagonalBound (hc : Pick (v C) a b x r) (hb0 : v B {b,w} ≤ v B {u})
    (hc0 : v C {b,w} ≤ v C {u}) (hk : v K {b,w} ≤ v K {x})
    {e : ℝ} (h : ∀ z, Rest a b z → v A {z} ≤ e) : v A {a,b} ≤ e := by
  apply le_of_not_ge
  intro he
  exact p.triple (fun z hz => keepAB p.t.ay p.t.by' ((h z hz).trans he))
    (dropTriple p.t.ab p.t.ay hb0)
    (dropTriple p.t.ab p.t.ay (hc0.trans (hc _ p.t.U p.t.dx.symm)))
    (dropTriple p.t.ab p.t.ay hk)

lemma diagonalK (hb : Pick (v B) a b x r) (hA : v A {a,b} ≤ v A ∅) (hB : v B {a,b} ≤ v B ∅)
    (z : Sweep v A B C a b u w) (hk : v K {b,w} ≤ v K {x}) : v K {a,b} ≤ v K {x} := by
  obtain ⟨j,hj,hmax⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v C) {a,b} (Finset.card_le_two.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hj
  have hh (l : Item) (hl : Rest a b l) : v C {l} ≤ v C {j} :=
    hmax l (by simp [hl.1,hl.2])
  have hC := p.third.diagonalBound hb z.1.2.le z.2.1.2.le hk hh
  apply le_of_not_ge
  intro e
  apply p.no
  refine serial p.s p.t.ab (Ne.symm hj.1) (Ne.symm hj.2) hA hB hC ?_
  intro l la lb _
  have hl : Rest a b l := ⟨la,lb⟩
  exact ⟨(p.left _ hl).1,(p.mid _ hl).1,hh l hl,(p.best _ hl).trans e⟩

lemma sharp (hb : v B {w} ≤ v B {u}) (hc : Pick (v C) a b x r)
    (hB : v B {a,b} ≤ v B ∅) (hC : v C {a,b} ≤ v C ∅)
    (hk : v K {a,b} ≤ v K {x}) : v A {a,b} ≤ v A {w} := by
  have t := p.t
  apply le_of_not_ge
  intro g
  apply p.no
  exact pairs4 p.s.reserve t.lastPair
    ⟨dropPair t.dy g,own t.ab (p.left _ t.U).2.1,own t.ab (p.left _ t.R).2.1⟩
    ⟨own t.dy hk,own t.dy (p.best _ t.U),own t.dy (p.best _ t.R)⟩
    ⟨single u hB,dropPair t.dy hb,single u (p.mid _ t.R).1⟩
    ⟨single r hC,dropPair t.dy (hc _ t.W t.dy.symm),single r (p.right _ t.U).1⟩

lemma maxBound (hc : Pick (v C) a b x r)
    (hB : v B {a,b} ≤ v B ∅) (hC : v C {a,b} ≤ v C ∅)
    (hk : v K {a,b} ≤ v K {x}) : v A {a,b} ≤ max (v A {u}) (v A {w}) := by
  rcases le_total (v B {w}) (v B {u}) with h|h
  · exact (p.sharp h hc hB hC hk).trans (le_max_right _ _)
  exact (p.swap.sharp h hc hB hC hk).trans (le_max_left _ _)

lemma markU (hb : Pick (v B) a b x r) (hc : Pick (v C) a b x u)
    (z : Sweep v A B C a b u w)
    (hA : v A {a,b} ≤ v A ∅) (hB : v B {a,b} ≤ v B ∅)
    (hC : v C {a,b} ≤ v C ∅) (hk : v K {a,b} ≤ v K {x}) : False := by
  have t := p.t
  have g := (p.changeMark.comparePairs hc).resolve_right (by
    intro h
    exact h.1.1.not_ge (z.1.2.le.trans (p.left _ t.U).2.1))
  have h := hc _ t.W t.dy.symm
  have h1 := p.middle.sharp h hb hC hB hk
  have h2 := (p.third.maxBound hb hA hB hk).trans (max_le le_rfl h)
  exact p.front.changeMark.swap.closeLast g.2.1.le h1 h2 hk

lemma takeU (hb : Pick (v B) a b x r) (hc : Pick (v C) a b x r)
    (hz : v A {b} ≤ v A {a,u}) (h : v A {w} ≤ v A {u})
    (hA : v A {a,b} ≤ v A ∅) (hB : v B {a,b} ≤ v B ∅)
    (hC : v C {a,b} ≤ v C ∅) (hk : v K {a,b} ≤ v K {x}) : False := by
  have h1 := p.front.sharp h hc hA hC hk
  have h2 := p.third.sharp h hb hA hB hk
  exact p.swap.closeLast hz h1 (h2.trans (hc _ p.t.W p.t.dy.symm)) hk

lemma markR (ha : Pick (v A) a b x r) (hb : Pick (v B) a b x r) (hc : Pick (v C) a b x r)
    (z : Sweep v A B C a b u w)
    (hA : v A {a,b} ≤ v A ∅) (hB : v B {a,b} ≤ v B ∅)
    (hC : v C {a,b} ≤ v C ∅) (hk : v K {a,b} ≤ v K {x}) : False := by
  rcases le_total (v A {w}) (v A {u}) with e|e
  · exact p.takeU hb hc z.1.1.le e hA hB hC hk
  rcases le_total (v B {w}) (v B {u}) with f|f
  · exact p.front.takeU ha hc z.2.1.1.le f hB hA hC hk
  have h1 := (p.maxBound hc hB hC hk).trans (max_le e le_rfl)
  have h2 := (p.front.maxBound hc hA hC hk).trans (max_le f le_rfl)
  exact p.third.swap.closeLast z.2.2.1.le h1 (h2.trans (hb _ p.t.W p.t.dy.symm)) hk

lemma mixedWins (ha : Pick (v A) a b x r) (hb : Pick (v B) a b x r)
    (z : Sweep v A B C a b u w) (y : Sweep v A B C b a u w) : False := by
  have hk := p.shadow (z.1.2.le.trans (p.left _ p.t.U).1)
    (z.2.1.2.le.trans (p.mid _ p.t.U).1) (z.2.2.2.le.trans (p.right _ p.t.U).2.1)
  have hA := p.middle.diagonalBound hb z.2.2.2.le z.2.1.2.le hk
    (fun _ h => (p.left _ h).1)
  have hB := p.cycle.diagonalBound ha z.2.2.2.le z.1.2.le hk
    (fun _ h => (p.mid _ h).1)
  have hC := p.third.diagonalBound hb z.1.2.le z.2.1.2.le hk
    (fun _ h => (p.right _ h).1)
  have hK := p.diagonalK hb hA hB z hk
  rcases p.pick C with h|h|h
  · exact p.markR ha hb h z hA hB hC hK
  · exact p.markU hb h z hA hB hC hK
  exact p.excludeW h z y

lemma sameMark (ha : Pick (v A) a b x r) (hb : Pick (v B) a b x r) : False := by
  rcases p.repeatedSplit ha hb with g|g <;> rcases p.swap.repeatedSplit ha hb with h|h
  · exact p.uniformWins hb g h
  · exact p.mixedWins ha hb g h
  · exact p.swap.mixedWins ha hb h g
  exact p.flip.uniformWins hb.flip h g

lemma twoMarks (ha : Pick (v A) a b x r) (hb : Pick (v B) a b x u) : False := by
  rcases p.pick C with h|h|h
  · exact p.middle.sameMark ha h
  · exact p.cycle.changeMark.sameMark hb h
  exact p.front.turn.distinctMarks hb ha h

lemma run (ha : Pick (v A) a b x r) : False := by
  rcases p.pick B with h|h|h
  · exact p.sameMark ha h
  · exact p.twoMarks ha h
  exact p.swap.twoMarks ha h

end Game
end EfRepeat

open EfRepeat Ef1SmallPairs in
theorem ef1_four_common_pair {v : Fin 4 → Finset (Fin (4+2)) → ℝ}
    {A B C K : Fin 4} {a b : Fin (4+2)}
    (hs : A ≠ B ∧ A ≠ C ∧ A ≠ K ∧ B ≠ C ∧ B ≠ K ∧ C ≠ K)
    (hab : a ≠ b)
    (h : ∀ i, i ≠ K → ∀ z, z ≠ a → z ≠ b →
      v i {z} ≤ v i ∅ ∧ v i {z} ≤ v i {a} ∧ v i {z} ≤ v i {b}) : Solution v := by
  obtain ⟨eab,eac,eak,ebc,ebk,eck⟩ := hs
  have s : Four A B C K := ⟨eab,eac,eak,ebc,ebk,eck⟩
  obtain ⟨x,hx,hx'⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v K) {a,b} (Finset.card_le_two.trans (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  obtain ⟨exa,exb⟩ := hx
  obtain ⟨r,hr,hr'⟩ := Ef1SmallPairs.best (n:=4) le_rfl (v A) {x,a,b}
    (Finset.card_le_three.trans (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  obtain ⟨erx,era,erb⟩ := hr
  obtain ⟨u,hu⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {r,x,a,b}
    (Finset.card_le_four.trans (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  obtain ⟨eur,eux,eua,eub⟩ := hu
  obtain ⟨w,hw⟩ := Ef1SmallPairs.fresh (n:=4) le_rfl {u,r,x,a,b}
    Finset.card_le_five
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  obtain ⟨ewu,ewr,ewx,ewa,ewb⟩ := hw
  have t : Six a b r x u w := ⟨hab,(Ne.symm era),(Ne.symm exa),(Ne.symm eua),(Ne.symm ewa),(Ne.symm erb),
    (Ne.symm exb),(Ne.symm eub),(Ne.symm ewb),erx,(Ne.symm eur),(Ne.symm ewr),(Ne.symm eux),(Ne.symm ewx),(Ne.symm ewu)⟩
  have low (i : Fin 4) (hi : i ≠ K) : Below (v i) a b := fun z hz => h i hi z hz.1 hz.2
  by_contra hno
  have p : EfRepeat.Game v A B C K a b r x u w :=
    ⟨s,t,low A eak,low B ebk,low C eck,fun z hz => hx' z (by simp [hz.1,hz.2]),hno⟩
  exact p.run (fun z hz hzx => hr' z (by simp [hzx,hz.1,hz.2]))

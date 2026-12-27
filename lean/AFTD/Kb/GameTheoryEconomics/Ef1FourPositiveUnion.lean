import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourMatched
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_four_positive_union

Topic: fair_division   Node: c6788e239cbf

Provenance: original. Related work: For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

Four agents with unrestricted real set valuations on six items admit a complete EF1 allocation with one deletion total per comparison whenever at least four distinct items are each worth at least empty or are a favorite singleton for at least one agent. The witnessing agent can depend on the item.
-/

namespace EfRich
open Finset EfRepeat Ef1SmallPairs
variable {v : Profile} {A B C D : Agent} {a b c d : Item}

def Eligible (u : Val) (x : Item) := u ∅ ≤ u {x} ∨ ∀ z, u {z} ≤ u {x}
def Limited (u : Val) (a b : Item) := ∀ z, Rest a b z → ¬ Eligible u z
def Rich (v : Profile) := ∀ a b c : Item, ∃ i z, Rest a b z ∧ z ≠ c ∧ Eligible (v i) z
def OpenTo (u : Val) (a b : Item) := ∃ z, Rest a b z ∧ Eligible u z

lemma blocked {u : Val} (h : Limited u a b) (z : Item) (e : Rest a b z) :
    u {z} ≤ u ∅ := le_of_not_ge (fun t => h z e (.inl t))

lemma top (u : Val) : ∃ x, ∀ z, u {z} ≤ u {x} := by
  obtain ⟨x,_,h⟩ := (univ : Finset Item).exists_max_image (fun z => u {z}) univ_nonempty
  exact ⟨x,fun z => h _ (mem_univ _)⟩

lemma wing {u : Val} (h : Limited u a b) (g : u {b} ≤ u {a}) : Wing u a b := by
  obtain ⟨x,hx⟩ := top u
  have hx' : u {x} ≤ u {a} := by
    by_cases e : x = a
    · rw [e]
    by_cases f : x = b
    · rw [f]; exact g
    exact (h x ⟨e,f⟩ (.inr hx)).elim
  exact fun z za zb => ⟨blocked h _ ⟨za,zb⟩,(hx z).trans hx'⟩

lemma limitedFlip {u : Val} (h : Limited u a b) : Limited u b a :=
  fun _ hz => h _ hz.flip

lemma both {u : Val} (h : Limited u a b) (p : u ∅ ≤ u {a}) (q : u ∅ ≤ u {b}) :
    Below u a b :=
  fun z hz => ⟨blocked h z hz,(blocked h z hz).trans p,(blocked h z hz).trans q⟩


lemma only {u : Val} (h : Limited u a b) (p : ¬ Below u a b) :
    u {a} ≤ u ∅ ∨ u {b} ≤ u ∅ := by
  by_contra! g
  exact p (both h g.1.le g.2.le)

lemma allFour (s : Four A B C D) (i : Agent) : i = A ∨ i = B ∨ i = C ∨ i = D := by
  have hu : ({A,B,C,D} : Finset Agent) = univ := by
    apply eq_univ_of_card
    simp [Agent,s.ab,s.ac,s.ad,s.bc,s.bd,s.cd]
  simpa only [mem_insert,mem_singleton] using
    (show i ∈ ({A,B,C,D} : Finset Agent) from hu.symm ▸ mem_univ _)

lemma fill (h : Rich v) (s : Four A B C D) (ea : Limited (v A) a b)
    (eb : Limited (v B) a b) (c : Item) : ∃ z, Rest a b z ∧ z ≠ c ∧
    (Eligible (v C) z ∨ Eligible (v D) z) := by
  obtain ⟨i,z,hz,hc,hi⟩ := h a b c
  refine ⟨z,hz,hc,?_⟩
  rcases allFour s i with u|u|u|u <;> subst i
  · exact (ea _ hz hi).elim
  · exact (eb _ hz hi).elim
  · exact .inl hi
  exact .inr hi

lemma applyPair (s : Four A B C D) (hab : a ≠ b) (ea : Limited (v A) a b)
    (eb : Below (v B) a b) (hc : Rest a b c) (hd : Rest a b d) (cd : c ≠ d)
    (pc : Room (v C) a b c) (pd : Eligible (v D) d)
    (ha : v C {a} ≤ v C ∅ ∨ v C {b} ≤ v C ∅ ∨ v C ∅ ≤ v C {c}) : Solution v := by
  have qd : Room (v D) a b d := pd.imp id (fun g z _ _ => Or.inl (g z))
  have p {u : Val} {a b : Item} (g : Below u a b) (z : Item) (hz : z ≠ a) : u {z} ≤ u {b} := by
    by_cases e : z = b
    · rw [e]
    exact (g _ ⟨hz,e⟩).2.2
  have yes {u : Val} {w x : Item} (g : Eligible u w) (e : x ≠ w) :
      u ∅ ≤ u {w} ∨ u {x} ≤ u ∅ := by
    rcases g with g|g
    · exact .inl g
    rcases le_total (u ∅) (u {w}) with q|q
    · exact .inl q
    exact .inr ((g _).trans q)
  rcases le_total (v A {b}) (v A {a}) with u|u
  · refine ef1_four_repeated_favorite s ⟨hab,hc.1.symm,hd.1.symm,hc.2.symm,hd.2.symm,cd⟩
      (wing ea u) (fun z za zb => ⟨(eb z ⟨za,zb⟩).1,(eb z ⟨za,zb⟩).2.1⟩)
      (p eb) pc qd ?_
    rcases ha with e|e|e
    · exact .inr ⟨.inr e,yes pd hd.1.symm⟩
    · exact .inl ⟨.inr e,yes pd hd.2.symm⟩
    exact .inl ⟨.inl e,yes pd hd.2.symm⟩
  refine ef1_four_repeated_favorite s ⟨hab.symm,hc.2.symm,hd.2.symm,hc.1.symm,hd.1.symm,cd⟩
    (wing (limitedFlip ea) u) (fun z zb za => ⟨(eb z ⟨za,zb⟩).1,(eb z ⟨za,zb⟩).2.2⟩)
    (p eb.flip) pc.rev
    qd.rev ?_
  rcases ha with e|e|e
  · exact .inl ⟨.inr e,yes pd hd.1.symm⟩
  · exact .inr ⟨.inr e,yes pd hd.2.symm⟩
  exact .inl ⟨.inl e,yes pd hd.1.symm⟩

lemma win3 (h : Rich v) (s : Four A B C D) (hab : a ≠ b)
    (ea : Limited (v A) a b) (eb : Limited (v B) a b) (ec : Limited (v C) a b)
    (pb : Below (v B) a b) (nc : ¬ Below (v C) a b) : Solution v := by
  obtain ⟨c,hc,hm⟩ := best (n:=4) le_rfl (v C) {a,b} (card_le_two.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hc
  obtain ⟨d,hd,dc,pd⟩ := fill h s ea eb c
  exact applyPair s hab ea pb hc hd dc.symm (.inr fun z za zb => Or.inl (hm _ (by simp [za,zb])))
    (pd.resolve_left (ec _ hd)) ((only ec nc).imp_right Or.inl)

lemma triple (h : Rich v) (s : Four A B C D) (hab : a ≠ b)
    (ea : Limited (v A) a b) (eb : Limited (v B) a b) (ec : Limited (v C) a b)
    (pb : Below (v B) a b) : Solution v := by
  by_cases pc : Below (v C) a b
  · by_cases pa : Below (v A) a b
    · apply ef1_four_common_pair (A:=A) (B:=B) (C:=C) (K:=D)
        ⟨s.ab,s.ac,s.ad,s.bc,s.bd,s.cd⟩ hab
      intro i hi z za zb
      rcases allFour s i with u|u|u|u <;> subst i
      · exact pa z ⟨za,zb⟩
      · exact pb z ⟨za,zb⟩
      · exact pc z ⟨za,zb⟩
      exact (hi rfl).elim
    exact win3 h s.middle.front.middle hab ec eb ea pb pa
  exact win3 h s hab ea eb ec pb pc


lemma win2 (h : Rich v) (s : Four A B C D) (hab : a ≠ b)
    (ea : Limited (v A) a b) (eb : Limited (v B) a b) (pb : Below (v B) a b) :
    Solution v := by
  have useCD {x y : Item} (e : x ≠ y) (hx : Rest a b x) (hy : Rest a b y)
      (px : Eligible (v C) x) (py : Eligible (v D) y) : Solution v := by
    refine applyPair s hab ea pb hx hy e (px.imp id (fun g z _ _ => Or.inl (g z))) py ?_
    rcases le_total (v C ∅) (v C {x}) with u|u
    · exact .inr (.inr u)
    rcases px with g|g
    · exact .inr (.inr g)
    exact .inl ((g _).trans u)
  by_cases pc : OpenTo (v C) a b
  · obtain ⟨x,hx,px⟩ := pc
    by_cases pd : OpenTo (v D) a b
    · obtain ⟨y,hy,py⟩ := pd
      by_cases ex : x = y
      · subst y
        obtain ⟨z,hz,ne,u⟩ := fill h s ea eb x
        exact u.elim (fun g => useCD ne hz hy g py) (fun g => useCD ne.symm hx hz px g)
      exact useCD ex hx hy px py
    exact triple h s.back hab ea eb (fun z hz u => pd ⟨z,hz,u⟩) pb
  exact triple h s hab ea eb (fun z hz u => pc ⟨z,hz,u⟩) pb

def Lonely (u : Val) (a : Item) := ∀ z, z ≠ a → ¬ Eligible u z

lemma twins (h : Rich v) (s : Four A B C D) (ea : Lonely (v A) a)
    (eb : Lonely (v B) a) : Solution v := by
  obtain ⟨b,hb,hm⟩ := best (n:=4) le_rfl (v B) {a} (by simp)
  have ba : b ≠ a := by simpa using hb
  obtain ⟨x,hx⟩ := top (v B)
  have ex : x = a := Classical.byContradiction fun u => eb _ u (.inr hx)
  subst x
  have g : Limited (v B) a b := fun z hz => eb _ hz.1
  exact win2 h s ba.symm (fun z hz => ea _ hz.1) g
    (fun z hz => ⟨blocked g _ hz,hx z,hm z (by simp [hz.1])⟩)

lemma alt {u : Val} (e : Limited u a b) (p : ¬ Below u a b) :
    Lonely u a ∨ Lonely u b := by
  by_cases ha : Eligible u a
  · have nb : ¬ Eligible u b := by
      intro hb
      apply p
      intro z hz
      have h := blocked e _ hz
      exact ⟨h,ha.elim h.trans (fun f => f z),hb.elim h.trans (fun f => f z)⟩
    left
    intro z za
    by_cases zb : z = b
    · subst z; exact nb
    exact e z ⟨za,zb⟩
  right
  intro z zb
  by_cases za : z = a
  · subst z; exact ha
  exact e z ⟨za,zb⟩

lemma winLimited (h : Rich v) (s : Four A B C D) (hab : a ≠ b)
    (ea : Limited (v A) a b) (eb : Limited (v B) a b) (ec : Limited (v C) a b) :
    Solution v := by
  by_cases pa : Below (v A) a b
  · exact win2 h s.front hab eb ea pa
  by_cases pb : Below (v B) a b
  · exact win2 h s hab ea eb pb
  by_cases pc : Below (v C) a b
  · exact win2 h s.middle hab ea ec pc
  rcases alt ea pa with u|u <;> rcases alt eb pb with w|w <;> rcases alt ec pc with z|z <;>
    first | exact twins h s u w | exact twins h s.middle u z | exact twins h s.cycle w z


lemma nextAgent (h : A ≠ B) (u : A ≠ C) (w : B ≠ C) : ∃ D, Four A B C D := by
  obtain ⟨D,hd⟩ := (show ∀ i j k : Fin 4, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l by decide +kernel) A B C
  exact ⟨D,h,u,hd.1,w,hd.2.1,hd.2.2⟩

lemma win (h : Rich v) (bad : ¬ Solution v) :
    ∃ q : Agent → Item, Function.Injective q ∧ ∀ i, Eligible (v i) (q i) := by
  classical
  let F (i : Agent) := univ.filter (Eligible (v i))
  have ins (s : Finset Agent) (i : Agent) (hi : i ∈ s) (x : Item) (u : Eligible (v i) x) :
      x ∈ s.biUnion F := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  suffices ∀ s : Finset Agent, s.card ≤ (s.biUnion F).card by
    obtain ⟨q,hq,u⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp this
    exact ⟨q,hq,fun i => (mem_filter.mp (u i)).2⟩
  intro s
  by_contra! he
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) he)
  obtain ⟨x,hx⟩ := top (v i)
  have hp := card_pos.mpr (show (s.biUnion F).Nonempty from ⟨x,ins s i hi x (.inr hx)⟩)
  have hs : s.card ≤ 4 := by simpa [Agent] using card_le_univ s
  have sz : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases sz with h2|h3|h4
  · obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp h2
    obtain ⟨Y,sub,_,hy⟩ := exists_subsuperset_card_eq (subset_univ (s.biUnion F))
      (show (s.biUnion F).card ≤ 1 by omega) (by decide)
    obtain ⟨a,ea⟩ := card_eq_one.mp hy
    have lone (j : Agent) (g : j ∈ s) : Lonely (v j) a := by
      intro z hz u
      have huu := sub (ins s j g z u)
      exact hz (by simpa [ea] using huu)
    obtain ⟨C,hc⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k by decide +kernel) A B
    obtain ⟨D,t⟩ := nextAgent ne hc.1 hc.2
    exact bad (twins h t (lone _ (by rw [eq]; simp)) (lone _ (by rw [eq]; simp)))
  · obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp h3
    obtain ⟨Y,sub,_,hy⟩ := exists_subsuperset_card_eq (subset_univ (s.biUnion F))
      (show (s.biUnion F).card ≤ 2 by omega) (by decide)
    obtain ⟨a,b,ne,ea⟩ := card_eq_two.mp hy
    have lim (j : Agent) (g : j ∈ s) : Limited (v j) a b := by
      intro z hz u
      have huu := sub (ins s j g z u)
      simp [ea,hz.1,hz.2] at huu
    obtain ⟨D,t⟩ := nextAgent ab ac bc
    exact bad (winLimited h t ne (lim _ (by rw [eq]; simp)) (lim _ (by rw [eq]; simp))
      (lim _ (by rw [eq]; simp)))
  have hu : s = univ := eq_univ_of_card s (by simpa [Agent] using h4)
  obtain ⟨Y,sub,_,hy⟩ := exists_subsuperset_card_eq (subset_univ (s.biUnion F))
    (show (s.biUnion F).card ≤ 3 by omega) (by decide)
  obtain ⟨a,b,c,_,_,_,ea⟩ := card_eq_three.mp hy
  obtain ⟨j,z,hz,zc,p⟩ := h a b c
  have huu := sub (ins s j (by rw [hu]; simp) z p)
  simp [ea,hz.1,hz.2,zc] at huu

end EfRich

open EfRich EfRepeat Ef1SmallPairs in
theorem ef1_four_positive_union (v : Fin 4 → Finset (Fin 6) → ℝ)
    (h : ∀ a b c : Fin 6, ∃ i x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
      (v i ∅ ≤ v i {x} ∨ ∀ y, v i {y} ≤ v i {x})) :
    ∃ f : Fin 6 → Fin 4, ∀ i j : Fin 4,
      let X : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter (fun g => f g = k)
      v i (X j) ≤ v i (X i) ∨
        ∃ g ∈ X i ∪ X j, v i ((X j).erase g) ≤ v i ((X i).erase g) := by
  change Solution v
  by_contra ho
  have r : Rich v := by
    intro a b c
    obtain ⟨i,x,ha,hb,hc,u⟩ := h a b c
    exact ⟨i,x,⟨ha,hb⟩,hc,u⟩
  obtain ⟨q,hq,hv⟩ := win r ho
  exact ho (ef1_four_matched v q hq hv)

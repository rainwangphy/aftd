import AFTD.Prelude

/-!
# mms_five_protected_concentration

Topic: fair_division   Node: f59d65efd515

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Concentration step in the protected-loss reduction mms_sparse_protected_choice. Uses the pivotal-label method from mms_five_two_conflicting_profiles.

Let T,A,B,C,D be finite types, of sizes at least 4, 0, 5, 5, 3 respectively. Color their product with colors 0 through 4. Two points of color 0 agreeing in T must agree in B,C or D. Two points of color 2 agreeing in B must agree in T,A or D. Two points of color 3 agreeing in C must agree in T,A or B. Two points of color 4 agreeing in D must agree in A,B or C. Let S,R,Q be sets of values of A,B,C respectively. At each value in S all points of color 1 with that value have one specified T coordinate, which may depend on the value. Impose the same condition on R with color 2 and Q with color 3. At least one of S,R,Q has size at most two.
-/

namespace MmsPivot
open Finset

variable {T A B C D : Type}

def single (P : T → A → Prop) (t : T) (a : A) : Prop :=
  P t a ∧ ∀ u, P u a → u = t

lemma pair {S : Finset A} (h : 2 ≤ S.card) :
    ∃ a : Fin 2 → A, Function.Injective a ∧ ∀ i, a i ∈ S := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
  refine ⟨![x,y],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]
  · intro i
    fin_cases i
    · exact hx
    · exact hy

lemma third [Fintype A] (h : 3 ≤ Fintype.card A) (a b : A) : ∃ c, c ≠ a ∧ c ≠ b := by
  classical
  by_contra! no
  have le : (univ : Finset A) ⊆ {a,b} := by
    intro c _
    by_cases eq : c = a
    · simp [eq]
    · simp [no c eq]
  have e := card_le_card le
  rw [card_univ] at e
  have z := card_insert_le a ({b} : Finset A)
  rw [card_singleton] at z
  omega

lemma abundant [Fintype T] [Nonempty T] [Fintype A]
    (P : T → A → Prop) (S : Finset A) (many : 3 ≤ S.card)
    (stars : ∀ a ∈ S, ∃ t, ∀ u, P u a → u = t) :
    ∃ bad : T, ∀ t, t ≠ bad →
      (∃ x : Fin 2 → A, Function.Injective x ∧ ∀ i, ¬P t (x i)) ∧
      (5 ≤ Fintype.card A → ∀ a b : A, ∃ c, c ≠ a ∧ c ≠ b ∧ ¬single P t c) := by
  classical
  let bin (t : T) := univ.filter (single P t)
  obtain ⟨bad,_,top⟩ := exists_max_image univ (fun t => (bin t).card) univ_nonempty
  refine ⟨bad,fun t ne => ?_⟩
  have dis : Disjoint (bin t) (bin bad) := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    exact ne ((mem_filter.mp hb).2.2 _ (mem_filter.mp ha).2.1)
  have half := top t (mem_univ _)
  change (bin t).card ≤ (bin bad).card at half
  have free (a : A) (ha : a ∈ S \ bin t) : ¬P t a := by
    obtain ⟨ha,n⟩ := mem_sdiff.mp ha
    obtain ⟨u,hu⟩ := stars a ha
    exact fun h => n (mem_filter.mpr ⟨mem_univ _,h,fun j hj => (hu j hj).trans (hu t h).symm⟩)
  constructor
  · by_cases h : 2 ≤ (bin bad).card
    · obtain ⟨x,inj,hx⟩ := pair h
      exact ⟨x,inj,fun i e => ne ((mem_filter.mp (hx i)).2.2 t e)⟩
    · have k : 2 ≤ (S \ bin t).card := by
        have := Finset.le_card_sdiff (bin t) S
        omega
      obtain ⟨x,inj,hx⟩ := pair k
      exact ⟨x,inj,fun i => free _ (hx i)⟩
  intro size a b
  have tot := card_le_univ (bin t ∪ bin bad)
  rw [card_union_of_disjoint dis] at tot
  by_contra! no
  have le : (univ : Finset A) ⊆ insert a (insert b (bin t)) := by
    intro c _
    by_cases ea : c = a
    · simp [ea]
    by_cases eb : c = b
    · simp [eb]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,no c ea eb⟩))
  have e := card_le_card le
  rw [card_univ] at e
  have := card_insert_le b (bin t)
  have := card_insert_le a (insert b (bin t))
  omega

lemma pick [Fintype T] (h : 4 ≤ Fintype.card T) (a b c : T) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  by_contra! no
  have le : (univ : Finset T) ⊆ {a,b,c} := by
    intro d _
    by_cases ea : d = a
    · simp [ea]
    by_cases eb : d = b
    · simp [eb]
    simp [no d ea eb]
  have e := card_le_card le
  rw [card_univ] at e
  have e1 := card_insert_le a ({b,c} : Finset T)
  have e2 := card_insert_le b ({c} : Finset T)
  rw [card_singleton] at e2
  omega

lemma step (i : Fin 2) : i+1 ≠ i := by revert i; decide

lemma away {X : Type} (v : Fin 2 → X) (inj : Function.Injective v) (x : X) :
    ∃ i, v i ≠ x := by
  by_contra! no
  exact zero_ne_one (inj ((no 0).trans (no 1).symm))

end MmsPivot

open MmsPivot

theorem mms_five_protected_concentration {T A B C D : Type}
    [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (hT : 4 ≤ Fintype.card T) (hB : 5 ≤ Fintype.card B)
    (hC : 5 ≤ Fintype.card C) (hD : 3 ≤ Fintype.card D)
    (f : T → A → B → C → D → Fin 5)
    (hit0 : ∀ t a b c d x y z w, f t a b c d = 0 → f t x y z w = 0 →
      b = y ∨ c = z ∨ d = w)
    (hit2 : ∀ t a b c d u x z w, f t a b c d = 2 → f u x b z w = 2 →
      t = u ∨ a = x ∨ d = w)
    (hit3 : ∀ t a b c d u x y w, f t a b c d = 3 → f u x y c w = 3 →
      t = u ∨ a = x ∨ b = y)
    (hit4 : ∀ t a b c d u x y z, f t a b c d = 4 → f u x y z d = 4 →
      a = x ∨ b = y ∨ c = z)
    (S : Finset A) (R : Finset B) (Q : Finset C)
    (sa : ∀ a ∈ S, ∃ t, ∀ u b c d, f u a b c d = 1 → u = t)
    (sb : ∀ b ∈ R, ∃ t, ∀ u a c d, f u a b c d = 2 → u = t)
    (sc : ∀ c ∈ Q, ∃ t, ∀ u a b d, f u a b c d = 3 → u = t) :
    S.card ≤ 2 ∨ R.card ≤ 2 ∨ Q.card ≤ 2 := by
  classical
  by_contra! many
  haveI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let pa (t : T) (a : A) := ∃ b c d, f t a b c d = 1
  let pb (t : T) (b : B) := ∃ a c d, f t a b c d = 2
  let pc (t : T) (c : C) := ∃ a b d, f t a b c d = 3
  obtain ⟨i,hi⟩ := abundant pa S many.1 (by
    intro a ha
    obtain ⟨t,ht⟩ := sa a ha
    exact ⟨t,fun u ⟨b,c,d,e⟩ => ht u b c d e⟩)
  obtain ⟨j,hj⟩ := abundant pb R many.2.1 (by
    intro b hb
    obtain ⟨t,ht⟩ := sb b hb
    exact ⟨t,fun u ⟨a,c,d,e⟩ => ht u a c d e⟩)
  obtain ⟨k,hk⟩ := abundant pc Q many.2.2 (by
    intro c hc
    obtain ⟨t,ht⟩ := sc c hc
    exact ⟨t,fun u ⟨a,b,d,e⟩ => ht u a b d e⟩)
  obtain ⟨t,ti,tj,tk⟩ := pick hT i j k
  obtain ⟨a,ia,fa⟩ := (hi t ti).1
  obtain ⟨b,ib,fb⟩ := (hj t tj).1
  obtain ⟨c,ic,fc⟩ := (hk t tk).1
  obtain ⟨b',b0,b1,nb⟩ := (hj t tj).2 hB (b 0) (b 1)
  obtain ⟨c',c0,c1,nc⟩ := (hk t tk).2 hC (c 0) (c 1)
  have bold (v) : b v ≠ b' := by fin_cases v <;> first | exact b0.symm | exact b1.symm
  have cold (w) : c w ≠ c' := by fin_cases w <;> first | exact c0.symm | exact c1.symm
  let g (u v w : Fin 2) (d : D) := f t (a u) (b v) (c w) d
  have two (u v w d) : g u v w d = 0 ∨ g u v w d = 4 := by
    have a1 : g u v w d ≠ 1 := fun e => fa u ⟨_,_,_,e⟩
    have b2 : g u v w d ≠ 2 := fun e => fb v ⟨_,_,_,e⟩
    have c3 : g u v w d ≠ 3 := fun e => fc w ⟨_,_,_,e⟩
    omega
  have jump (u v w d) (e : g u v w d = 0) (x d') (ne : d' ≠ d) :
      g x v w d' = 0 := by
    have r : g (x+1) (v+1) (w+1) d' = 4 := by
      apply (two _ _ _ _).resolve_left
      intro r
      exact (hit0 _ _ _ _ _ _ _ _ _ r e).elim (fun h => step v (ib h))
        (fun h => h.elim (fun h => step w (ic h)) ne)
    apply (two _ _ _ _).resolve_right
    intro z
    exact (hit4 _ _ _ _ _ _ _ _ _ r z).elim (fun h => step x (ia h))
      (fun h => h.elim (fun h => step v (ib h)) (fun h => step w (ic h)))
  let H (v w : Fin 2) := ∃ u d, g u v w d = 0
  have zero (v w) (h : H v w) (u d) : g u v w d = 0 := by
    obtain ⟨x,y,e⟩ := h
    obtain ⟨z,zy,zd⟩ := third hD y d
    exact jump x v w z (jump x v w y e x z zy) u d zd.symm
  have four (v w) (h : ¬ H v w) (u d) : g u v w d = 4 :=
    (two _ _ _ _).resolve_left (fun e => h ⟨_,_,e⟩)
  let d₀ := Classical.choice (inferInstance : Nonempty D)
  have diff (v w v' w' : Fin 2) (e : v ≠ v') (r : w ≠ w') : H v w ↔ ¬ H v' w' := by
    constructor
    · intro s t'
      obtain ⟨d,hd,_⟩ := third hD d₀ d₀
      exact (hit0 _ _ _ _ _ _ _ _ _ (zero v w s 0 d) (zero v' w' t' 0 d₀)).elim
        (fun h => e (ib h)) (fun h => h.elim (fun h => r (ic h)) hd)
    intro s
    by_contra y
    exact (hit4 _ _ _ _ _ _ _ _ _ (four v w y 0 d₀) (four v' w' s 1 d₀)).elim
      (fun h => zero_ne_one (ia h)) (fun h => h.elim (fun h => e (ib h)) (fun h => r (ic h)))
  have uniform (v v' w) (p : H v w) : H v' w := by
    by_contra q
    have forced (u d) : f t (a u) b' (c (w+1)) d = 2 := by
      obtain ⟨d',hd,_⟩ := third hD d d
      have n0 : f t (a u) b' (c (w+1)) d ≠ 0 := by
        intro l
        exact (hit0 _ _ _ _ _ _ _ _ _ (zero v w p 0 d') l).elim (bold _)
          (fun h => h.elim (fun h => step w (ic h.symm)) hd)
      have n4 : f t (a u) b' (c (w+1)) d ≠ 4 := by
        intro l
        exact (hit4 _ _ _ _ _ _ _ _ _ (four v' w q (u+1) d) l).elim
          (fun h => step u (ia h)) (fun h => h.elim (bold _) (fun h => step w (ic h.symm)))
      have n1 : f t (a u) b' (c (w+1)) d ≠ 1 := fun e => fa u ⟨_,_,_,e⟩
      have n3 : f t (a u) b' (c (w+1)) d ≠ 3 := fun e => fc _ ⟨_,_,_,e⟩
      omega
    refine nb ⟨⟨_,_,_,forced 0 d₀⟩,?_⟩
    rintro s ⟨x,y,z,h⟩
    obtain ⟨u,ne⟩ := away a ia x
    obtain ⟨d,nd,_⟩ := third hD z z
    exact (hit2 _ _ _ _ _ _ _ _ _ h (forced u d)).resolve_right
      (fun r => r.elim ne.symm nd.symm)
  obtain ⟨p,s,hp,hs⟩ : ∃ p s, H 0 p ∧ ¬ H 0 s := by
    by_cases h : H 0 0
    · exact ⟨0,1,h,fun l => (diff 0 0 1 1 zero_ne_one zero_ne_one).mp h (uniform 0 1 1 l)⟩
    · have r : H 1 1 := (diff 1 1 0 0 one_ne_zero one_ne_zero).mpr h
      exact ⟨1,0,uniform 1 0 1 r,h⟩
  have forced (u v d) : f t (a u) (b v) c' d = 3 := by
    obtain ⟨d',hd,_⟩ := third hD d d
    have n0 : f t (a u) (b v) c' d ≠ 0 := by
      intro l
      exact (hit0 _ _ _ _ _ _ _ _ _ (zero _ _ (uniform 0 (v+1) p hp) 0 d') l).elim
        (fun h => step v (ib h)) (fun h => h.elim (cold _) hd)
    have r : ¬H (v+1) s := fun y => hs (uniform _ 0 s y)
    have n4 : f t (a u) (b v) c' d ≠ 4 := by
      intro l
      exact (hit4 _ _ _ _ _ _ _ _ _ (four _ _ r (u+1) d) l).elim
        (fun h => step u (ia h)) (fun h => h.elim (fun h => step v (ib h)) (cold _))
    have n1 : f t (a u) (b v) c' d ≠ 1 := fun e => fa u ⟨_,_,_,e⟩
    have n2 : f t (a u) (b v) c' d ≠ 2 := fun e => fb v ⟨_,_,_,e⟩
    omega
  refine nc ⟨⟨_,_,_,forced 0 0 d₀⟩,?_⟩
  rintro s' ⟨x,y,z,h⟩
  obtain ⟨u,ne⟩ := away a ia x
  obtain ⟨v,nd⟩ := away b ib y
  exact (hit3 _ _ _ _ _ _ _ _ _ h (forced u v d₀)).resolve_right
    (fun r => r.elim ne.symm nd.symm)

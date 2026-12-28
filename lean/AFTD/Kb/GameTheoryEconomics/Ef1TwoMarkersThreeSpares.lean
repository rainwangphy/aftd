import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_two_markers_three_spares

Topic: fair_division   Node: 224f574dd827

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Local test with fixed bases and marker deletions in the AFTD campaign on ef1_arbitrary_valuations_four_agents. Experiments 86914.

For n observers with arbitrary real rankings of n+1 fixed private bases with subsets of two moving items, suppose each has a strict favorite among the bare bases. A placement assigns both items. The observers take distinct slots and must pass EF1 against every slot by deleting at most one moving item total per comparison. The remaining slot is spare. If three distinct slots can each be spare in some placement, some seating has two distinct occupied slots each sharing a shortening with a possible spare in the same slot. A shortening keeps or removes one moving item. The witnessing placements may differ.
-/

namespace EfTwoMovers
open Finset Function
abbrev S (n : ℕ) := Fin (n+1)
abbrev M := Fin 4
abbrev Profile (n : ℕ) := Fin n → S n → M → ℝ
variable {n : ℕ} {v : Profile n} {x y d s t : S n} {p : Fin n → S n}

/-- The two markers have bits one and two. Each slot also has a fixed private base. -/
def mask (x y s : S n) : M :=
  if s = x then if s = y then 3 else 1 else if s = y then 2 else 0

def short (a b : M) : Prop :=
  a = b ∨ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)

abbrev can (u : S n → M → ℝ) (x y s t : S n) : Prop :=
  (∃ m, short m (mask x y s) ∧ u t (mask x y t) ≤ u s m) ∨
  (∃ m, short m (mask x y t) ∧ u t m ≤ u s (mask x y s))

def spare (v : Profile n) (x y d : S n) : Prop :=
  ∃ f : Fin n → S n, Injective f ∧ (∀ i, f i ≠ d) ∧ ∀ i t, can (v i) x y (f i) t

def exposed (v : Profile n) (d : S n) : Prop := ∃ x y, spare v x y d

def light (v : Profile n) (d : S n) : Prop :=
  ∃ x y, spare v x y d ∧ (d ≠ x ∨ d ≠ y)

def covered (v : Profile n) (x y s : S n) : Prop :=
  ∃ a b, spare v a b s ∧ ∃ m, short m (mask x y s) ∧ short m (mask a b s)

def win (v : Profile n) : Prop :=
  ∃ x y d s t, spare v x y d ∧ s ≠ d ∧ t ≠ d ∧ s ≠ t ∧
    covered v x y s ∧ covered v x y t

def first (v : Profile n) (p : Fin n → S n) : Prop :=
  ∀ i s, s ≠ p i → v i s 0 < v i (p i) 0

lemma clear (x y s : S n) (h : s ≠ x ∨ s ≠ y) : short 0 (mask x y s) := by
  unfold mask short
  split_ifs <;> simp_all

lemma bare (hx : s ≠ x) (hy : s ≠ y) : mask x y s = 0 := by
  simp [mask, hx, hy]

lemma light.cover (a : light v s) (h : s ≠ x ∨ s ≠ y) : covered v x y s := by
  obtain ⟨i,j,w,m⟩ := a
  exact ⟨i,j,w,0,clear _ _ _ h,clear _ _ _ m⟩

lemma exposed.cover (a : exposed v s) (h : x ≠ y) (w : s = x ∨ s = y) :
    covered v x y s := by
  obtain ⟨i,j,u⟩ := a
  refine ⟨i,j,u,?_⟩
  by_cases q : s ≠ i ∨ s ≠ j
  · exact ⟨0,clear _ _ _ (by grind),clear _ _ _ q⟩
  push Not at q
  obtain ⟨rfl,rfl⟩ := q
  rcases w with rfl|rfl
  · exact ⟨1, by simp [mask,h,short], by simp [mask,short]⟩
  · exact ⟨2, by simp [mask,Ne.symm h,short], by simp [mask,short]⟩

lemma served (hp : Injective p) (miss : ∀ i, p i ≠ d) (hs : s ≠ d) : ∃ i, p i = s := by
  have e : univ.image p = univ.erase d := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_erase.mpr ⟨miss i,mem_univ _⟩
    simp [card_image_of_injective _ hp,card_erase_of_mem,S]
  have := mem_image.mp (show s ∈ univ.image p from e.symm ▸ mem_erase.mpr ⟨hs,mem_univ _⟩)
  exact ⟨this.choose,this.choose_spec.2⟩

lemma omitted (p : Fin n → S n) : ∃ d, ∀ i, p i ≠ d := by
  by_contra! h
  have hh : Surjective p := h
  have := Fintype.card_le_of_surjective p hh
  simp [S] at this

lemma compare_bare {u : S n → M → ℝ} (h : can u x x s t) (a : s ≠ x) (b : t ≠ x) :
    u t 0 ≤ u s 0 := by
  simpa [can,bare a a,bare b b,short] using h

lemma stacked (a : exposed v s) (b : ¬ light v s) : spare v s s s := by
  obtain ⟨x,y,h⟩ := a
  have sx : s = x := by by_contra e; exact b ⟨x,y,h,.inl e⟩
  have sy : s = y := by by_contra e; exact b ⟨x,y,h,.inr e⟩
  subst x y
  exact h

lemma rigid (h : first v p) {f : Fin n → S n} (pass : ∀ i t, can (v i) x x (f i) t)
    (i : Fin n) (a : f i ≠ x) (b : p i ≠ x) : f i = p i := by
  by_contra ne
  exact (h i _ ne).not_ge (compare_bare (pass i _) a b)

lemma split_pass (h : first v p) (ne : x ≠ y) (i : Fin n)
    (a : p i ≠ x) (b : p i ≠ y) (t : S n) : can (v i) x y (p i) t := by
  right
  refine ⟨0, clear _ _ _ (by grind), ?_⟩
  rw [bare a b]
  by_cases e : t = p i
  · exact le_of_eq (congrArg (fun z => v i z 0) e)
  exact (h i t e).le

lemma swap (h : first v p) (inj : Injective p) (miss : ∀ i, p i ≠ d)
    (i : Fin n) (hx : x = p i ∨ y = p i) (hd : x = d ∨ y = d)
    (weak : ((∀ t, t ≠ p i → v i t 0 ≤ v i d 0) ∧
       v i (p i) (mask x y (p i)) ≤ v i d 0) ∨
      v i (p i) 0 ≤ v i d (mask x y d)) : spare v x y (p i) := by
  have ne : x ≠ y := by have := miss i; grind
  let f := fun j => if j = i then d else p j
  refine ⟨f,?_,?_,?_⟩
  · intro a b ab
    unfold f at ab
    split_ifs at ab <;> grind [Injective]
  · intro j
    unfold f
    split <;> grind [Injective]
  intro j t
  by_cases e : j = i
  · subst j
    simp only [f,if_true]
    rcases weak with ⟨backup,w⟩|w
    · by_cases a : t = p i
      · subst t
        exact .inl ⟨0,clear _ _ _ (by grind),w⟩
      by_cases b : t = d
      · subst t
        exact .inl ⟨_,.inl rfl,le_rfl⟩
      exact .inl ⟨0,clear _ _ _ (by grind),by
        rw [bare (show t ≠ x by grind) (show t ≠ y by grind)]
        exact backup t a⟩
    exact .inr ⟨0,clear _ _ _ (by grind),by
      by_cases a : t = p i
      · rwa [a]
      exact (h i t a).le.trans w⟩
  simp only [f, if_neg e]
  exact split_pass h ne j (by grind [Injective]) (by grind [Injective]) _

lemma split (h : first v p) (inj : Injective p) (miss : ∀ i, p i ≠ d)
    (i : Fin n) : spare v (p i) d d ∨ spare v (p i) d (p i) := by
  by_cases b : v i (p i) 0 ≤ v i d (mask (p i) d d)
  · exact .inr (swap h inj miss i (.inl rfl) (.inr rfl) (.inr b))
  left
  refine ⟨p,inj,miss,?_⟩
  intro j t
  by_cases e : j = i
  · subst j
    by_cases a : t = p i
    · subst t
      exact .inl ⟨_,.inl rfl,le_rfl⟩
    left
    refine ⟨0,clear _ _ _ (.inr (miss i)),?_⟩
    by_cases c : t = d
    · subst t
      exact le_of_not_ge b
    rw [bare a c]
    exact (h i t a).le
  exact split_pass h (miss i) j (inj.ne e) (miss j) t

/-- When a favorite can only be spare with both markers, its voter
ranks the missing slot above all other alternatives. -/
lemma backup (h : first v p) (inj : Injective p) (miss : ∀ i, p i ≠ d)
    (i : Fin n) (a : exposed v (p i)) (b : ¬ light v (p i)) :
    ∀ t, t ≠ p i → v i t 0 ≤ v i d 0 := by
  obtain ⟨f,hf,avoid,w⟩ := stacked a b
  obtain ⟨j,e⟩ := served hf avoid (miss i).symm
  have ji : j = i := by
    by_contra ne
    exact miss j ((rigid h w j (avoid j) (inj.ne ne)).symm.trans e)
  subst j
  intro t ne
  rw [← e]
  exact compare_bare (w i t) (avoid i) ne

lemma safe (h : first v p) (inj : Injective p) (miss : ∀ i, p i ≠ d)
    (i : Fin n) (a : exposed v (p i)) (b : ¬ light v (p i))
    (ne : x ≠ y) (hit : p i = x ∨ p i = y) (t : S n) : can (v i) x y (p i) t := by
  by_cases e : t = p i
  · subst t
    exact .inl ⟨_,.inl rfl,le_rfl⟩
  right
  refine ⟨0,clear _ _ _ (by grind),?_⟩
  have bk := backup h inj miss i a b
  apply (bk t e).trans
  by_contra! loss
  rcases hit with hx|hy
  · subst x
    apply b
    refine ⟨p i,d,swap h inj miss i (.inl rfl) (.inr rfl) (.inl ⟨bk,?_⟩),.inr (miss i)⟩
    simpa [mask,ne,miss i] using loss.le
  · subst y
    apply b
    refine ⟨d,p i,swap h inj miss i (.inr rfl) (.inl rfl) (.inl ⟨bk,?_⟩),.inl (miss i)⟩
    simpa [mask,ne.symm,miss i] using loss.le

lemma heavy_pair (h : first v p) (a : exposed v s) (b : ¬ light v s)
    (c : exposed v t) (e : ¬ light v t) (ne : s ≠ t) : win v := by
  have inj : Injective p := by
    intro i j eq
    by_cases z : p i = s
    · obtain ⟨f,hf,m,w⟩ := stacked c e
      apply hf
      rw [rigid h w i (m i) (by grind), rigid h w j (m j) (by grind),eq]
    obtain ⟨f,hf,m,w⟩ := stacked a b
    apply hf
    rw [rigid h w i (m i) z,rigid h w j (m j) (by grind),eq]
  obtain ⟨d,miss⟩ := omitted p
  have lit : light v d := by
    have someFav : ∃ i, ¬ light v (p i) := by
      by_cases m : s = d
      · obtain ⟨i,hi⟩ := served inj miss (show t ≠ d by grind)
        exact ⟨i,hi.symm ▸ e⟩
      obtain ⟨i,hi⟩ := served inj miss m
      exact ⟨i,hi.symm ▸ b⟩
    obtain ⟨i,hi⟩ := someFav
    rcases split h inj miss i with w|w
    · exact ⟨_,_,w,.inl (miss i).symm⟩
    exact (hi ⟨_,_,w,.inr (miss i)⟩).elim
  have sd : s ≠ d := fun eq => b (eq.symm ▸ lit)
  have td : t ≠ d := fun eq => e (eq.symm ▸ lit)
  refine ⟨s,t,d,s,t,⟨p,inj,miss,?_⟩,sd,td,ne,a.cover ne (.inl rfl),c.cover ne (.inr rfl)⟩
  intro i j
  by_cases xs : p i = s
  · exact safe h inj miss i (xs.symm ▸ a) (xs.symm ▸ b) ne (.inl xs) j
  by_cases xt : p i = t
  · exact safe h inj miss i (xt.symm ▸ c) (xt.symm ▸ e) ne (.inr xt) j
  exact split_pass h ne i xs xt j

lemma three (w : spare v x y d) {a b c : S n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : covered v x y a) (B : covered v x y b) (C : covered v x y c) : win v := by
  by_cases ad : a = d
  · exact ⟨_,_,_,b,c,w,by grind,by grind,bc,B,C⟩
  by_cases bd : b = d
  · exact ⟨_,_,_,a,c,w,ad,by grind,ac,A,C⟩
  exact ⟨_,_,_,a,b,w,ad,bd,ab,A,B⟩

lemma light_triple (h : first v p) {a b c : S n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : light v a) (B : light v b) (C : light v c) : win v := by
  by_contra bad
  have form {r q z : S n} (w : spare v r q z) :
      r = q ∧ (r = a ∨ r = b ∨ r = c) ∧ z ≠ r := by
    have cut : ∀ u, light v u → (u ≠ r ∨ u ≠ q ∨ u = z) → covered v r q u := by
      intro u L e
      by_cases eq : u = z
      · subst u
        exact ⟨_,_,w,_,.inl rfl,.inl rfl⟩
      exact L.cover (by grind)
    have : ¬ ((a ≠ r ∨ a ≠ q ∨ a = z) ∧ (b ≠ r ∨ b ≠ q ∨ b = z) ∧
        (c ≠ r ∨ c ≠ q ∨ c = z)) :=
      fun e => bad (three w ab ac bc (cut _ A e.1) (cut _ B e.2.1) (cut _ C e.2.2))
    grind
  have rep : ∃ i j, i ≠ j ∧ p i = p j := by
    by_contra! no
    have inj : Injective p := fun i j e => by by_contra ne; exact no i j ne e
    obtain ⟨z,m⟩ := omitted p
    have fav : ∃ _ : Fin n, True := by
      by_cases az : a = z
      · exact ⟨(served inj m (show b ≠ z by grind)).choose,trivial⟩
      exact ⟨(served inj m az).choose,trivial⟩
    obtain ⟨i,_⟩ := fav
    rcases split h inj m i with w|w <;> exact m i (form w).1
  obtain ⟨i,j,ij,e⟩ := rep
  have noRep {z : S n} (L : light v z) : p i ≠ z := by
    obtain ⟨r,q,w,_⟩ := L
    obtain ⟨rfl,_,zr⟩ := form w
    obtain ⟨f,hf,m,pass⟩ := w
    intro eq
    have g (k : Fin n) (hk : p k = z) : f k = r := by
      by_contra ne
      exact m k ((rigid h pass k ne (by grind)).trans hk)
    exact ij (hf ((g i eq).trans (g j (e.symm.trans eq)).symm))

  have notFav {z : S n} (L : light v z) (k : Fin n) : p k ≠ z := by
    obtain ⟨r,q,w,_⟩ := L
    obtain ⟨rfl,D,zr⟩ := form w
    have nr : p i ≠ r := by
      have := noRep A
      have := noRep B
      have := noRep C
      grind
    have nz := noRep (show light v z from ⟨r,r,w,.inl zr⟩)
    obtain ⟨f,hf,m,pass⟩ := w
    intro eq
    have fk : f k = r := by
      by_contra ne
      exact m k ((rigid h pass k ne (by grind)).trans eq)
    have g (l : Fin n) (hl : p i = p l) : f l = p l :=
      rigid h pass l (by intro z'; have := hf (z'.trans fk.symm); grind) (by grind)
    exact ij (hf ((g i rfl).trans (e.trans (g j e).symm)))
  have nb := notFav B
  have nc := notFav C
  obtain ⟨r,q,w,_⟩ := A
  obtain ⟨rfl,D,ar⟩ := form w
  obtain ⟨f,hf,m,pass⟩ := w
  have impossible (z : S n) (na : z ≠ a) (nr : z ≠ r) (nf : ∀ l, p l ≠ z) : False := by
    obtain ⟨l,hl⟩ := served hf m na
    exact nf l ((rigid h pass l (by grind) (by
      have := nb l
      have := nc l
      grind)).symm.trans hl)
  by_cases br : b = r
  · exact impossible c ac.symm (by grind) nc
  exact impossible b ab.symm br nb

lemma pair_of_three (h : first v p) {a b c : S n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : exposed v a) (B : exposed v b) (C : exposed v c) : win v := by
  by_cases l : light v a
  · by_cases m : light v b
    · by_cases q : light v c
      · exact light_triple h ab ac bc l m q
      exact ⟨c,c,c,a,b,stacked C q,ac,bc,ab,l.cover (.inl ac),m.cover (.inl bc)⟩
    by_cases q : light v c
    · exact ⟨b,b,b,a,c,stacked B m,ab,bc.symm,ac,l.cover (.inl ab),q.cover (.inl bc.symm)⟩
    exact heavy_pair h B m C q bc
  by_cases m : light v b
  · by_cases q : light v c
    · exact ⟨a,a,a,b,c,stacked A l,ab.symm,ac.symm,bc,m.cover (.inl ab.symm),q.cover (.inl ac.symm)⟩
    exact heavy_pair h A l C q ac
  exact heavy_pair h A l B m ab

end EfTwoMovers

open EfTwoMovers in
theorem ef1_two_markers_three_spares {n : ℕ} (v : Profile n) (p : Fin n → S n)
    (h : first v p) (a b c : S n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : exposed v a) (B : exposed v b) (C : exposed v c) : win v :=
  pair_of_three h ab ac bc A B C

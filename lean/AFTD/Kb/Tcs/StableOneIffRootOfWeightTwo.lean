import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionTwoSmallDomainMaximum

/-!
# stable_one_iff_root_of_weight_two

Topic: learning   Node: 29f18c2e8dd9

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Take a retained coordinate of the full zero sample. The predictions on all zero pairs containing it are zero, forcing incompatible singleton predictions if the first test fails. If two neighbors pass the second test, the winner on the negative pair cannot predict the opposite edge. Conversely clear a nonroot coordinate that is positive in only one word, retaining it whenever observed positive. In the remaining class all positive axes lie on at most two incident pairs, and a ranked singleton rule works on the resulting three axes.

Let H be a binary class on a finite nonempty domain containing the zero word, with at most two ones per word. It has a stable learner of size one exactly when some coordinate x satisfies both conditions. First, if y and z can be positive together, the slice x=0 cannot realize both patterns 10 and 01 on y,z. Second, at most one y occurs positively with x and also positively without x. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace ThinStar
variable {X : Type*} {H : Set (X → Bool)}
open scoped Classical
noncomputable section

def Thin (H : Set (X → Bool)) : Prop :=
  ∀ h∈H, ∀ a b c, h a=true → h b=true → h c=true → a=b ∨ a=c ∨ b=c

def Joint (H : Set (X → Bool)) (a b : X) : Prop :=
  ∃ h∈H, h a=true ∧ h b=true

def Branch (H : Set (X → Bool)) (x y : X) : Prop :=
  Joint H x y ∧ ∃ h∈H, h x=false ∧ h y=true

def Cross (H : Set (X → Bool)) (x y z : X) : Prop :=
  ∃ h∈H, h x=false ∧ h y=true ∧ h z=false

def Root (H : Set (X → Bool)) (x : X) : Prop :=
  (∀ y z, Joint H y z → Cross H x y z → Cross H x z y → False) ∧
  (∀ y z, Branch H x y → Branch H x z → y=z)

abbrev Data (X : Type*) := Finset (X × Bool)
abbrev Map (X : Type*) := Data X → X → Bool

def Good (A : Map X) (H : Set (X → Bool)) :=
  ∀ S : Data X, is_realizable_sample H S →
    (∀ e∈S, A S e.1=e.2) ∧
    ∃ C⊆S, C.card≤1 ∧ ∀ R : Data X, C⊆R → R⊆S → A R=A S
variable {A : Map X}

lemma winner (a : Good A H) {S : Data X} (ne : S.Nonempty)
    (m : is_realizable_sample H S) :
    ∃ e∈S, (∀ d∈S, A {e} d.1=d.2) ∧
      ∀ R : Data X, e∈R → R⊆S → A R=A {e} := by
  obtain ⟨c,C,i,b,t⟩ := a S m
  obtain ⟨e,u,d⟩ : ∃ e∈S,C⊆{e} := by
    by_cases h : C=∅
    · obtain ⟨e,u⟩ := ne
      exact ⟨e,u,h ▸ empty_subset _⟩
    obtain ⟨e,rfl⟩ := card_eq_one.mp (show C.card=1 from
      le_antisymm b (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
    exact ⟨e,i (mem_singleton_self e),Subset.rfl⟩
  have q := t _ d (singleton_subset_iff.mpr u)
  refine ⟨e,u,by rw [q];exact c,?_⟩
  exact fun R v w => (t _ (d.trans (singleton_subset_iff.mpr v)) w).trans q.symm

lemma pair (a : Good A H) {h : X → Bool} (m : h∈H) (x y : X) :
    A {(x,h x)} y=h y ∨ A {(y,h y)} x=h x := by
  obtain ⟨e,s,c,_⟩ := winner a (S:={(x,h x),(y,h y)}) (by simp)
    ⟨h,m,by simp⟩
  simp only [mem_insert,mem_singleton] at s
  rcases s with rfl|rfl
  · exact Or.inl (c (y,h y) (by simp))
  exact Or.inr (c (x,h x) (by simp))

def ZeroAt (A : Map X) (x : X) : Prop :=
  ∀ y, A {(x,false),(y,false)}=(fun _ => false)

lemma pick [Fintype X] [Nonempty X] (a : Good A H) (z : (fun _ => false)∈H) :
    ∃ x, ZeroAt A x := by
  let S : Data X := univ.image (fun y : X => (y,false))
  have m (y : X) : (y,false)∈S := mem_image_of_mem _ (mem_univ y)
  obtain ⟨e,b,c,t⟩ := winner a (S:=S) ⟨_,m (Classical.arbitrary X)⟩
    ⟨_,z,by intro d hd;obtain ⟨y,_,rfl⟩ := mem_image.mp hd;rfl⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp b
  refine ⟨x,fun y => ?_⟩
  rw [t _ (by simp) (insert_subset (m x) (singleton_subset_iff.mpr (m y)))]
  exact funext fun i => c (i,false) (m i)

lemma forced (a : Good A H) {x y z : X} (b : ZeroAt A x) (w : Cross H x y z) :
    A {(y,true)} x=false ∧ A {(y,true)} z=false := by
  obtain ⟨h,u,r,s,t⟩ := w
  obtain ⟨e,v,c,d⟩ := winner a (S:={(x,false),(y,true),(z,false)}) (by simp)
    ⟨h,u,by simp [r,s,t]⟩
  by_cases p : e=(y,true)
  · subst e
    exact ⟨c (x,false) (by simp),c (z,false) (by simp)⟩
  have q : e∈({(x,false),(z,false)} : Data X) := by simpa [p] using v
  have l := d _ q (by simp [insert_subset_iff])
  rw [b z] at l
  have f : A {e} y=true := c (y,true) (by simp)
  rw [←l] at f
  contradiction

lemma left_neg (a : Good A H) {x y : X} (b : ZeroAt A x) (w : Branch H x y) :
    A {(y,true)} x=false := by
  obtain ⟨h,u,r,s⟩ := w.2
  exact (forced a b (z:=x) ⟨h,u,r,s,r⟩).1

lemma right_pos (a : Good A H) {x y : X} (b : ZeroAt A x) (w : Branch H x y) :
    A {(x,true)} y=true := by
  obtain ⟨h,u,r,s⟩ := w.1
  have p := pair a u x y
  simpa [r,s,left_neg a b w] using p

lemma conflict (a : Good A H) (l : Thin H) {x y z : X}
    (b : ZeroAt A x) (wy : Branch H x y) (wz : Branch H x z)
    (e : y≠z) (f : A {(y,false)} z=false) : False := by
  have q (v : X) (p : Branch H x v) : x≠v := by
    obtain ⟨h,_,u,w⟩ := p.2
    rintro rfl;exact Bool.false_ne_true (u.symm.trans w)
  obtain ⟨h,m,r,t⟩ := wz.1
  have s : h y=false := Bool.eq_false_iff.mpr (fun w =>
    (l h m x y z r w t).elim (q y wy) (fun v => v.elim (q z wz) e))
  obtain ⟨i,d,c,_⟩ := winner a (S:={(x,true),(y,false),(z,true)}) (by simp)
    ⟨h,m,by simp [r,s,t]⟩
  simp only [mem_insert,mem_singleton] at d
  rcases d with rfl|rfl|rfl
  · exact (Ne.symm Bool.false_ne_true) ((right_pos a b wy).symm.trans (c (y,false) (by simp)))
  · exact Bool.false_ne_true (f.symm.trans (c (z,true) (by simp)))
  exact Bool.false_ne_true ((left_neg a b wz).symm.trans (c (x,true) (by simp)))

lemma necessary [Fintype X] [Nonempty X] (l : Thin H) (u : (fun _ => false)∈H)
    (h : has_stable_sample_compression H 1) : ∃ x, Root H x := by
  obtain ⟨A,a⟩ := h
  obtain ⟨x,b⟩ := pick (A:=A) a u
  refine ⟨x,?_,?_⟩
  · rintro y z ⟨h,m,r,s⟩ w v
    have q := pair (A:=A) a m y z
    simp [r,s,(forced (A:=A) a b w).2,(forced (A:=A) a b v).2] at q
  intro y z w v
  by_contra e
  rcases pair (A:=A) a u y z with q|q
  · exact conflict a l b w v e q
  exact conflict a l b v w (Ne.symm e) q
end
end ThinStar

open Finset
namespace ThinStar
open scoped Classical
noncomputable section
variable {X I : Type*}

lemma ranked [Nonempty I] (r : I → X → Bool) (p : X → Bool → X → Bool) (w : I → X → ℕ)
    (consistent : ∀ i x y, w i x ≤ w i y → p x (r i x) y = r i y)
    (coherent : ∀ i j x y, r i x=r j x → r i y=r j y →
      w i x ≤ w i y → w j y ≤ w j x → ∀ z, p x (r i x) z=p y (r j y) z) :
    has_stable_sample_compression (Set.range r) 1 := by
  let Wins := fun (S : Data X) (i : I) (x : X × Bool) =>
    x∈S ∧ (∀ d∈S, r i d.1=d.2) ∧ ∀ d∈S,w i x.1≤w i d.1
  have chooseRule (S : Data X) : ∃ v : X → Bool, ∀ i x, Wins S i x → v = p x.1 x.2 := by
    by_cases m : ∃ i x,Wins S i x
    · obtain ⟨i,x,xs,h,k⟩ := m
      refine ⟨p x.1 x.2,?_⟩
      rintro j y ⟨ys,g,l⟩
      have c := coherent i j x.1 y.1 ((h _ xs).trans (g _ xs).symm)
        ((h _ ys).trans (g _ ys).symm) (k _ ys) (l _ xs)
      rw [h _ xs,g _ ys] at c
      exact funext c
    exact ⟨fun _ => false,fun i x d => False.elim (m ⟨i,x,d⟩)⟩
  choose A a using chooseRule
  refine ⟨A,?_⟩
  rintro S ⟨_,⟨i,rfl⟩,h⟩
  by_cases u : S.Nonempty
  · obtain ⟨x,m,b⟩ := S.exists_min_image (fun d => w i d.1) u
    have e := a S i x ⟨m,h,b⟩
    refine ⟨?_,{x},singleton_subset_iff.mpr m,by simp,?_⟩
    · intro d s
      rw [e,←h _ m,consistent i x.1 d.1 (b _ s),h _ s]
    intro R c l
    rw [e]
    exact a R i x ⟨c (mem_singleton_self _),fun d v => h d (l v),fun d v => b d (l v)⟩
  rw [not_nonempty_iff_eq_empty.mp u]
  simp

def row (i : Fin 5) (x : Fin 4) : Bool :=
  (![0,2,3,4,5] i : ℕ).testBit x.val
def play (x : Fin 4) (b : Bool) (z : Fin 4) : Bool :=
  ((if b then ![5,3,4,0] else ![2,0,1,0]) x : ℕ).testBit z.val
def score (i : Fin 5) : Fin 4 → ℕ :=
  ![![1,0,2,3],![0,1,2,3],![2,0,1,3],![2,1,0,3],![0,2,1,3]] i

set_option maxRecDepth 4096 in
lemma base : has_stable_sample_compression (Set.range row) 1 := by
  apply ranked row play score
  · decide +kernel
  decide +kernel

variable {H : Set (X → Bool)}
lemma pairBase (x y : X) (c : ∀ h∈H, ∀ a,h a=true → a=x ∨ a=y) :
    has_stable_sample_compression H 1 := by
  let f := fun a : X => if a=x then (0 : Fin 4) else if a=y then 1 else 3
  refine SevenRows.pullback base f H ?_
  have b : ∀ u v : Bool, ∃ i, row i 0=u ∧ row i 1=v ∧ row i 3=false := by decide +kernel
  intro h m
  obtain ⟨i,l,r,d⟩ := b (h x) (h y)
  refine ⟨row i,⟨i,rfl⟩,?_⟩
  funext a
  by_cases e : a=x
  · subst a;simp [f,l]
  by_cases s : a=y
  · subst a;simp [f,e,r]
  have t := Bool.eq_false_iff.mpr (fun ha => (c h m a ha).elim e s)
  simp [f,e,s,d,t]

lemma forkBase (x y z : X)
    (c : ∀ h∈H, ∀ a,h a=true → a=x ∨ a=y ∨ a=z)
    (u : ∀ h∈H, h x=true → h z=true → False)
    (w : ∀ h∈H, h y=true → h x=true ∨ h z=true) :
    has_stable_sample_compression H 1 := by
  let f := fun a : X => if a=x then (1 : Fin 4) else if a=y then 0 else if a=z then 2 else 3
  refine SevenRows.pullback base f H ?_
  have b : ∀ p q t : Bool,(p=true → t=true → False) → (q=true → p=true ∨ t=true) →
      ∃ i, row i 1=p ∧ row i 0=q ∧ row i 2=t ∧ row i 3=false := by decide +kernel
  intro h m
  obtain ⟨i,l,r,j,d⟩ := b (h x) (h y) (h z) (u h m) (w h m)
  refine ⟨row i,⟨i,rfl⟩,?_⟩
  funext a
  by_cases e : a=x
  · subst a;simp [f,l]
  by_cases s : a=y
  · subst a;simp [f,e,r]
  by_cases k : a=z
  · subst a;simp [f,e,s,j]
  have t := Bool.eq_false_iff.mpr (fun ha => (c h m a ha).elim e (fun v => v.elim s k))
  simp [f,e,s,k,d,t]
end
end ThinStar

open Finset
namespace ThinStar
open scoped Classical
noncomputable section
variable {X : Type*} {H : Set (X → Bool)} {x : X}

def Private (H : Set (X → Bool)) (a : X) (h : X → Bool) : Prop :=
  h∈H ∧ h a=true ∧ ∀ g∈H,g a=true → g=h
def Free (H : Set (X → Bool)) (x : X) : Prop :=
  ∀ a,a≠x → ∀ h, ¬Private H a h

def dropBit (a : X) (h : X → Bool) (i : X) : Bool := if i=a then false else h i

lemma peel {a : X} {h : X → Bool} (p : Private H a h)
    (s : has_stable_sample_compression (dropBit a '' H) 1) :
    has_stable_sample_compression H 1 := by
  obtain ⟨A,d⟩ := s
  let B := fun S : Data X => if (a,true)∈S then h else A S
  refine ⟨B,?_⟩
  rintro S ⟨g,m,c⟩
  by_cases q : (a,true)∈S
  · have e := p.2.2 g m (c (a,true) q)
    subst g
    refine ⟨by simpa [B,q] using c,{(a,true)},singleton_subset_iff.mpr q,by simp,?_⟩
    intro R u _
    simp [B,q,u (mem_singleton_self _)]
  have r : is_realizable_sample (dropBit a '' H) S := by
    refine ⟨_,⟨g,m,rfl⟩,?_⟩
    rintro ⟨i,b⟩ hi
    by_cases t : i=a
    · subst i
      cases b
      · simp [dropBit]
      exact False.elim (q hi)
    simpa [dropBit,t] using (show dropBit a g i=b by
      simpa [dropBit,t] using (c (i,b) hi))
  obtain ⟨l,C,i,b,w⟩ := d S r
  refine ⟨by simpa [B,q] using l,C,i,b,?_⟩
  intro R u v
  simp [B,q,show (a,true)∉R from fun t => q (v t),w _ u v]

lemma positive {a i : X} {g : X → Bool} (v : dropBit a g i=true) :
    i≠a ∧ g i=true := by
  by_cases h : i=a
  · simp [h,dropBit] at v
  exact ⟨h,by simpa [dropBit,h] using v⟩

lemma thinDrop (l : Thin H) (a : X) : Thin (dropBit a '' H) := by
  rintro _ ⟨h,m,rfl⟩ u v w p q t
  exact l h m u v w (positive p).2 (positive q).2 (positive t).2

lemma rootDrop (p : Root H x) {a : X} (e : a≠x) : Root (dropBit a '' H) x := by
  have j (u v : X) (d : Joint (dropBit a '' H) u v) : Joint H u v := by
    obtain ⟨_,⟨h,t,rfl⟩,r,s⟩ := d
    exact ⟨h,t,(positive r).2,(positive s).2⟩
  have f (u v : X) (d : Cross (dropBit a '' H) x u v) (n : v≠a) : Cross H x u v := by
    obtain ⟨_,⟨h,t,rfl⟩,r,s,w⟩ := d
    exact ⟨h,t,by simpa [dropBit,Ne.symm e] using r,(positive s).2,
      by simpa [dropBit,n] using w⟩
  have b (u : X) (d : Branch (dropBit a '' H) x u) : Branch H x u := by
    obtain ⟨_,⟨h,t,rfl⟩,r,s⟩ := d.2
    exact ⟨j _ _ d.1,h,t,by simpa [dropBit,Ne.symm e] using r,(positive s).2⟩
  refine ⟨?_,fun y z u v => p.2 _ _ (b _ u) (b _ v)⟩
  intro y z l u v
  have q := j _ _ l
  obtain ⟨_,⟨h,t,rfl⟩,r,s⟩ := l
  exact p.1 y z q (f _ _ u (positive s).1) (f _ _ v (positive r).1)

lemma alternate (l : Thin H) (p : Free H x) {a b : X}
    (e : a≠x) (n : a≠b) (q : Joint H a b) : ∃ g∈H, g a=true ∧ g b=false := by
  obtain ⟨h,m,u,v⟩ := q
  by_contra k
  refine p a e h ⟨m,u,?_⟩
  intro g r t
  have w : g b=true := Bool.eq_true_of_not_eq_false (fun z => k ⟨g,r,t,z⟩)
  funext i
  by_cases d : a=i
  · subst i;exact t.trans u.symm
  by_cases f : b=i
  · subst i;exact w.trans v.symm
  have z (h : X → Bool) (m : h∈H) (u : h a=true) (v : h b=true) : h i=false :=
    Bool.eq_false_iff.mpr (fun o => (l _ m a b i u v o).elim n (fun j => j.elim d f))
  exact (z _ r t w).trans (z _ m u v).symm

lemma partner (p : Free H x) {a : X} (e : a≠x) {h : X → Bool} (m : h∈H) (u : h a=true) :
    ∃ b, a≠b ∧ Joint H a b := by
  by_contra k
  have z (g : X → Bool) (r : g∈H) (t : g a=true) (i : X) (d : a≠i) : g i=false :=
    Bool.eq_false_iff.mpr (fun j => k ⟨i,d,g,r,t,j⟩)
  refine p a e h ⟨m,u,?_⟩
  intro g r t
  funext i
  by_cases d : a=i
  · subst i;exact t.trans u.symm
  exact (z g r t i d).trans (z h m u i d).symm

lemma swap {a b : X} (j : Joint H a b) : Joint H b a := by
  obtain ⟨g,m,r,s⟩ := j
  exact ⟨g,m,s,r⟩

lemma terminal (l : Thin H) (p : Free H x) (q : Root H x) :
    has_stable_sample_compression H 1 := by
  obtain ⟨y,d⟩ : ∃ y,∀ a, a≠x → Joint H a x → a=y := by
    by_cases b : ∃ y, Branch H x y
    · obtain ⟨y,b⟩ := b
      refine ⟨y,?_⟩
      intro a e j
      obtain ⟨h,m,r,s⟩ := alternate l p e e j
      exact q.2 a y ⟨swap j,h,m,s,r⟩ b
    refine ⟨x,?_⟩
    intro a e j
    obtain ⟨h,m,r,s⟩ := alternate l p e e j
    exact False.elim (b ⟨a,swap j,h,m,s,r⟩)
  have away (a : X) (e : a≠x) (f : a≠y) {g : X → Bool}
      (m : g∈H) (v : g a=true) : g x=false :=
    Bool.eq_false_iff.mpr (fun w => f (d a e ⟨g,m,v,w⟩))
  have special (a : X) (e : a≠x) (f : a≠y) {g : X → Bool}
      (m : g∈H) (v : g a=true) :
      Joint H y a ∧ ∀ h∈H,h y=true → h x=true ∨ h a=true := by
    obtain ⟨b,n,j⟩ := partner p e m v
    have nb : b≠x := by rintro rfl;exact f (d a e j)
    obtain ⟨w,k,r,s⟩ := alternate l p e n j
    have c : Cross H x a b := ⟨w,k,away a e f k r,r,s⟩
    have t (h : X → Bool) (m : h∈H) (u : h b=true) : h x=true ∨ h a=true := by
      by_cases i : h x=true
      · exact Or.inl i
      exact Or.inr (Bool.eq_true_of_not_eq_false fun o =>
        q.1 a b j c ⟨h,m,Bool.eq_false_iff.mpr i,u,o⟩)
    obtain ⟨h,m,r,s⟩ := alternate l p nb (Ne.symm n) (swap j)
    have bxy := d b nb ⟨h,m,r,(t h m r).resolve_right (by simp [s])⟩
    subst b
    exact ⟨swap j,t⟩
  by_cases existsZ : ∃ z, z≠x ∧ z≠y ∧ ∃ g∈H,g z=true
  · obtain ⟨z,e,f,g,m,v⟩ := existsZ
    obtain ⟨_,w⟩ := special z e f m v
    refine forkBase x y z ?_ (fun h k u t => Bool.false_ne_true ((away z e f k t).symm.trans u)) w
    intro h k a u
    by_cases i : a=x
    · exact Or.inl i
    by_cases o : a=y
    · exact Or.inr (Or.inl o)
    obtain ⟨b,r,t,j⟩ := (special a i o k u).1
    have s := (w b r t).resolve_left (by simp [away a i o r j])
    exact Or.inr (Or.inr ((l b r a y z j t s).resolve_left o |>.resolve_right (Ne.symm f)))
  refine pairBase x y ?_
  intro h k a u
  by_cases e : a=x
  · exact Or.inl e
  exact Or.inr (of_not_not fun i => existsZ ⟨a,e,i,h,k,u⟩)

lemma suff (l : Thin H) (q : Root H x) (W : Finset X)
    (covers : ∀ h∈H,∀ a,h a=true → a∈W) : has_stable_sample_compression H 1 := by
  induction W using Finset.strongInductionOn generalizing H with
  | _ W ih =>
    by_cases p : Free H x
    · exact terminal l p q
    unfold Free at p
    push Not at p
    obtain ⟨a,e,h,v⟩ := p
    have u := covers h v.1 a v.2.1
    refine peel v (ih (W.erase a) (erase_ssubset u) (thinDrop l a) (rootDrop q e) ?_)
    rintro _ ⟨g,m,rfl⟩ i d
    exact mem_erase.mpr ⟨(positive d).1,covers _ m i (positive d).2⟩
end
end ThinStar

open ThinStar in

theorem stable_one_iff_root_of_weight_two {X : Type*} [Fintype X] [Nonempty X]
    (H : Set (X → Bool)) (z : (fun _ => false)∈H) (l : Thin H) :
    has_stable_sample_compression H 1 ↔ ∃ x, Root H x := by
  exact ⟨necessary l z,fun ⟨_,p⟩ => suff l p univ (fun _ _ _ _ => mem_univ _)⟩

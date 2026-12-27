import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_vacancy_layers

Topic: fair_division   Node: 572b5fdee2ac

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Pruning reduction for the fourth observer of OP-4560. Its second step is ef1_four_vacancy_second_round.

Hold three real-valued observers fixed. Call an assignment available if these observers can take distinct slots of a four-slot partition, comparing by EF1 with every slot. A shortening is the same bundle or that bundle minus one item. Every available assignment gives moves from the spare to a shortening of each assigned bundle, and from each shortening of the spare to all the original assigned bundles. Initially all bundles survive. Keep a bundle at the next round if it has a move all of whose targets survived the previous round. For every k there is a surviving bundle in round k exactly when each k-valued utility can find a move with every target valued at most the source. Additionally, EF1 for every binary fourth utility is equivalent to the existence of an available assignment in which each assigned bundle has a shortening that is a shortening of some possible spare.
-/

namespace EfVacant
open Finset
variable {X : Type} {k m : ℕ}

/-- A move at x names one comparison target per rival. -/
abbrev Game (X : Type) := X → (Fin 3 → X) → Prop

def survives (g : Game X) : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ y, g x y ∧ ∀ i, survives g n (y i)

def beats (g : Game X) (u : X → Fin k) := ∃ x y, g x y ∧ ∀ i, u (y i) ≤ u x

lemma longer (g : Game X) (u : X → Fin k) (bad : ¬ beats g u) :
    ∀ n x, survives g n x → n + (u x).val < k := by
  intro n
  induction n with
  | zero => intro x _; simpa using (u x).isLt
  | succ n ih =>
    intro x h
    obtain ⟨y,move,steps⟩ := h
    have rise : ∃ i, u x < u (y i) := by
      by_contra! no
      exact bad ⟨x,y,move,no⟩
    obtain ⟨i,hi⟩ := rise
    have := ih _ (steps i)
    change (u x).val < (u (y i)).val at hi
    omega

lemma layers (g : Game X) (k : ℕ) :
    (∀ u : X → Fin k, beats g u) ↔ ∃ x, survives g k x := by
  classical
  constructor
  · intro win
    by_contra! empty
    have stop (x : X) : ∃ n, ¬ survives g n x := ⟨k,empty x⟩
    let time (x : X) := Nat.find (stop x)
    have lost (x : X) : ¬ survives g (time x) x := Nat.find_spec (stop x)
    have pos (x : X) : 0 < time x := by
      have h := lost x
      by_contra! no
      rw [Nat.eq_zero_of_le_zero no] at h
      exact h trivial
    have limit (x : X) : time x ≤ k := Nat.find_min' (stop x) (empty x)
    let u (x : X) : Fin k := ⟨k - time x,by have := pos x; have := limit x; omega⟩
    obtain ⟨x,y,move,better⟩ := win u
    apply lost x
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pos x).ne'
    rw [hn]
    refine ⟨y,move,?_⟩
    intro i
    by_contra missing
    have hy : time (y i) ≤ n := Nat.find_min' (stop (y i)) missing
    have h : k - time (y i) ≤ k - time x := (better i)
    have := limit x
    omega
  rintro ⟨x,hx⟩ u
  by_contra bad
  have := longer g u bad k x hx
  omega

abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev TripleProfile (m : ℕ) := Fin 3 → Bag m → ℝ

def Test {α : Type} [LE α] (u : Bag m → α) (A B : Bag m) : Prop :=
  u B ≤ u A ∨ ∃ g ∈ A ∪ B, u (B.erase g) ≤ u (A.erase g)

/-- The fourth observer gets X. The others get R in their own order. -/
def Available (v : TripleProfile m) (X : Bag m) (R : Fin 3 → Bag m) : Prop :=
  (∃ A : Fin 4 → Bag m, (∀ g, ∃! a, g ∈ A a) ∧
    ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∃ t, (∀ i, f i ≠ t) ∧
    X = A t ∧ ∀ i, R i = A (f i)) ∧
  (∀ i, Test (v i) (R i) X) ∧ (∀ i j, Test (v i) (R i) (R j))

def Short (x X : Bag m) := x = X ∨ ∃ g ∈ X, x = X.erase g

/-- All the comparisons use the same side for the permitted deletion. -/
def move (v : TripleProfile m) : Game (Bag m) := fun x y =>
  ∃ X R, Available v X R ∧
    ((x = X ∧ ∀ i, Short (y i) (R i)) ∨ (Short x X ∧ y = R))

def possible (v : TripleProfile m) (x : Bag m) :=
  ∃ X R, Available v X R ∧ Short x X

def second (v : TripleProfile m) :=
  ∃ X R, Available v X R ∧ ∀ i, ∃ y, Short y (R i) ∧ possible v y

def Binary (v : TripleProfile m) :=
  ∀ u : Bag m → Fin 2, ∃ X R, Available v X R ∧ ∀ i, Test u X (R i)

variable {v : TripleProfile m} {x : Bag m}

lemma first : survives (move v) 1 x ↔ possible v x := by
  constructor
  · rintro ⟨y,⟨X,R,h,hx⟩,_⟩
    exact ⟨X,R,h,hx.elim (fun w => Or.inl w.1) (fun w => w.1)⟩
  rintro ⟨X,R,h,hx⟩
  exact ⟨R,⟨X,R,h,Or.inr ⟨hx,rfl⟩⟩,fun _ => trivial⟩

lemma two : (∃ x, survives (move v) 2 x) ↔ second v := by
  constructor
  · rintro ⟨x,y,⟨X,R,h,hx⟩,p⟩
    refine ⟨X,R,h,fun i => ⟨y i,?_,first.mp (p i)⟩⟩
    rcases hx with h|⟨_,rfl⟩
    · exact h.2 i
    exact .inl rfl
  rintro ⟨X,R,h,w⟩
  choose y small good using w
  exact ⟨X,y,⟨X,R,h,.inl ⟨rfl,small⟩⟩,fun i => first.mpr (good i)⟩

lemma apart {X : Bag m} {R : Fin 3 → Bag m} (h : Available v X R) (i : Fin 3) :
    Disjoint X (R i) := by
  obtain ⟨⟨A,part,f,_,t,ne,rfl,eq⟩,_⟩ := h
  rw [eq]
  exact disjoint_left.mpr fun g hg h' => ne i ((part g).unique h' hg)

lemma test_iff {α : Type} [LinearOrder α] {u : Bag m → α} {A B : Bag m}
    (h : Disjoint A B) :
    Test u A B ↔ (∃ Y, Short Y B ∧ u Y ≤ u A) ∨ (∃ X, Short X A ∧ u B ≤ u X) := by
  constructor
  · rintro (e|⟨g,hg,e⟩)
    · exact .inl ⟨B,.inl rfl,e⟩
    rcases mem_union.mp hg with a|b
    · rw [erase_eq_of_notMem (disjoint_left.mp h a)] at e
      exact .inr ⟨_,.inr ⟨g,a,rfl⟩,e⟩
    rw [erase_eq_of_notMem (disjoint_right.mp h b)] at e
    exact .inl ⟨_,.inr ⟨g,b,rfl⟩,e⟩
  rintro (⟨Y,rfl|⟨g,hg,rfl⟩,e⟩|⟨X,rfl|⟨g,hg,rfl⟩,e⟩)
  · exact .inl e
  · right
    exact ⟨g,mem_union_right _ hg,by rwa [erase_eq_of_notMem (disjoint_right.mp h hg)]⟩
  · exact .inl e
  right
  exact ⟨g,mem_union_left _ hg,by rwa [erase_eq_of_notMem (disjoint_left.mp h hg)]⟩

lemma sufficient (v : TripleProfile m) {u : Bag m → Fin k} (w : beats (move v) u) :
    ∃ X R, Available v X R ∧ ∀ i, Test u X (R i) := by
  obtain ⟨x,y,⟨X,R,h,hx⟩,pass⟩ := w
  refine ⟨X,R,h,fun i => (test_iff (apart h i)).mpr ?_⟩
  rcases hx with ⟨rfl,a⟩|⟨a,rfl⟩
  · exact .inl ⟨y i,a i,pass i⟩
  exact .inr ⟨x,a,pass i⟩

lemma necessary {u : Bag m → Fin 2} {X : Bag m} {R : Fin 3 → Bag m}
    (h : Available v X R) (pass : ∀ i, Test u X (R i)) : beats (move v) u := by
  by_cases good : ∃ x, Short x X ∧ u x = 1
  · obtain ⟨x,hx,eq⟩ := good
    refine ⟨x,R,⟨X,R,h,.inr ⟨hx,rfl⟩⟩,?_⟩
    intro i
    rw [eq]
    exact (show ∀ j : Fin 2, j ≤ 1 by decide) _
  have all (i : Fin 3) : ∃ y, Short y (R i) ∧ u y ≤ u X := by
    rcases (test_iff (apart h i)).mp (pass i) with e|⟨x,hx,l⟩
    · exact e
    have no : u x ≠ 1 := fun e => good ⟨x,hx,e⟩
    have small := (show ∀ a b : Fin 2, a ≠ 1 → a ≤ b by decide) (u x) (u X) no
    exact ⟨_,.inl rfl,l.trans small⟩
  choose y sy b using all
  exact ⟨X,y,⟨X,R,h,.inl ⟨rfl,sy⟩⟩,b⟩

end EfVacant

open EfVacant in
theorem ef1_four_vacancy_layers {m : ℕ} (v : TripleProfile m) :
    (∀ k : ℕ, (∀ u : Bag m → Fin k, beats (move v) u) ↔ ∃ x, survives (move v) k x) ∧
    (Binary v ↔ second v) := by
  refine ⟨layers _,?_⟩
  rw [← two,← layers]
  constructor
  · intro h u
    obtain ⟨X,R,hA,w⟩ := h u
    exact necessary hA w
  exact fun h u => sufficient _ (h u)

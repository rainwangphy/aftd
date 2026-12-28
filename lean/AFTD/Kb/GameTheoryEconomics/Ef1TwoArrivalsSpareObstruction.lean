import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_two_arrivals_spare_obstruction

Topic: fair_division   Node: 64cceb4cf086

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. A fixed partial allocation and two arriving items, with unrestricted one-item deletions. Related work on restoring fairness after changes https://arxiv.org/abs/2410.14421 and fixed allocations https://arxiv.org/pdf/2511.03629#page=24. Experiments 86960, 86964, 86966.

For every natural number n, take n+4 slots and five items numbered 0 through 4. There exists one valuation u from bundles of these five items to natural numbers for which all four of the following assertions hold. Use base with items 2,3 at slot 0, item 4 at slot 1, and the remaining slots empty. The completion place x y adds item 0 at x and item 1 at y. The predicate canSpare u A d means that each slot i other than d passes the EF1 test under u against every slot j of A. A comparison allows at most one total deletion from either side, including an old item. First, for every d, canSpare u base d. Second, for every x,y,d, canSpare u (place x y) d holds if and only if x=d and y=d. Third, for every d there exist x,y such that canSpare u (place x y) d. Fourth, for every seven slots x,y,d,i,r,s,t, if canSpare u (place x y) d and i differs from d and canSpare u (place r s) t, then place x y i and place r s t do not meet. Meeting means they admit a common shortening, with each bundle shortened by zero or one item. The two completions in this last assertion are independent.
-/

namespace EfTwoArrivals
open EfVacant
abbrev S (n : ℕ) := Fin (n+4)
abbrev K := Fin 3
abbrev Load := Fin 4
variable {n : ℕ}

/-- The old items are 2,3,4. The new items are 0 and 1. -/
def old (k : K) : Bag 5 := if k = 0 then {2,3} else if k = 1 then {4} else ∅
def markers (m : Load) : Bag 5 :=
  if m = 0 then ∅ else if m = 1 then {0} else if m = 2 then {1} else {0,1}

def bundle (k : K) (m : Load) := old k ∪ markers m

/-- A single valuation of actual bundles, including private erasures. -/
def score (B : Bag 5) : ℕ :=
  if B = {2,3} then 4 else if B = {4} then 3 else
  if 0 ∉ B ∧ 1 ∉ B then 1 else if 0 ∈ B ∧ 1 ∈ B then 0 else
  if 2 ∈ B ∨ 3 ∈ B then 2 else 0

def kind (s : S n) : K := if s.val = 0 then 0 else if s.val = 1 then 1 else 2
def add (x y s : S n) : Load :=
  if s = x then if s = y then 3 else 1 else if s = y then 2 else 0

def base (s : S n) := bundle (kind s) 0
def place (x y s : S n) := bundle (kind s) (add x y s)

/-- All but d are occupied by identical observers. -/
def canSpare (u : Bag 5 → ℕ) (A : S n → Bag 5) (d : S n) :=
  ∀ i, i ≠ d → ∀ j, Test u (A i) (A j)

def meets (A B : Bag 5) := ∃ C, Short C A ∧ Short C B

lemma bare : ∀ k l : K, Test score (bundle k 0) (bundle l 0) ∧
    Test score (bundle k 0) (bundle l 3) := by
  unfold Test
  decide +kernel

lemma blocked : ∀ k l : K, l ≠ 2 → ¬Test score (bundle k 3) (bundle l 0) := by
  unfold Test
  decide +kernel

lemma small : ∀ i j : Load, (i = 1 ∨ i = 2) → (j = 0 ∨ j = 1 ∨ j = 2) →
    ¬Test score (bundle 2 j) (bundle 0 i) := by
  unfold Test
  decide +kernel

lemma lacks : ∀ k : K, k ≠ 0 → ∀ i : Load, (i = 1 ∨ i = 2) →
    ¬Test score (bundle k i) (bundle 0 0) := by
  unfold Test
  decide +kernel

lemma separated : ∀ k l : K, ¬meets (bundle k 0) (bundle l 3) := by
  intro k l
  rintro ⟨C,x,y⟩
  have impossible : ∀ s t : K, ¬Short (bundle s 0) (bundle t 3) ∧
      ∀ g : Fin 5, ¬ Short ((bundle s 0).erase g) (bundle t 3) := by
    unfold Short
    decide +kernel
  rcases x with rfl|⟨g,_,rfl⟩
  · exact (impossible k l).1 y
  exact (impossible k l).2 g y

lemma law (x y d : S n) : canSpare score (place x y) d ↔ x = d ∧ y = d := by
  let a : S n := ⟨0, by omega⟩
  let b : S n := ⟨1, by omega⟩
  have ka : kind a = 0 := by simp [kind,a]
  have kb : kind b = 1 := by simp [kind,b]
  constructor
  · intro w
    by_cases eq : x = y
    · subst y
      by_cases xd : x = d
      · exact ⟨xd,xd⟩
      by_cases xa : x = a
      · subst x
        have ab : b ≠ a := by simp [a,b]
        have h := w a xd b
        simp only [place,add,if_true,ab,if_false,ka,kb] at h
        exact (blocked 0 1 (by decide) h).elim
      have h := w x xd a
      simp only [place,add,if_true,Ne.symm xa,if_false,ka] at h
      exact (blocked _ 0 (by decide) h).elim
    have hit (z : S n) (e : z = x ∨ z = y) : add x y z = 1 ∨ add x y z = 2 := by
      unfold add
      split_ifs <;> grind
    by_cases touch : a = x ∨ a = y
    · obtain ⟨z,kz,zd⟩ : ∃ z : S n, kind z = 2 ∧ z ≠ d := by
        by_cases g : d.val = 2
        · exact ⟨⟨3,by omega⟩,by simp [kind],by intro e; have := congrArg Fin.val e; simp at this; omega⟩
        exact ⟨⟨2,by omega⟩,by simp [kind],by intro e; have := congrArg Fin.val e; simp at this; omega⟩
      have h := w z zd a
      simp only [place,kz,ka] at h
      have hz : add x y z = 0 ∨ add x y z = 1 ∨ add x y z = 2 := by
        unfold add
        split_ifs <;> grind
      exact (small _ _ (hit a touch) hz h).elim
    obtain ⟨z,matchZ,zd⟩ : ∃ z, (z = x ∨ z = y) ∧ z ≠ d := by
      by_cases e : x = d
      · exact ⟨y,.inr rfl,by grind⟩
      exact ⟨x,.inl rfl,e⟩
    have h := w z zd a
    have az : a ≠ z := by grind
    have kz : kind z ≠ 0 := by
      have h0 : z.val ≠ 0 := fun e => az (Fin.ext e.symm)
      simp [kind,h0]
      split <;> decide
    have none : add x y a = 0 := by
      simp [add,not_or.mp touch]
    simp only [place,none,ka] at h
    exact (lacks _ kz _ (hit z matchZ) h).elim
  rintro ⟨xd,yd⟩ i hi j
  subst d
  subst y
  by_cases e : j = x
  · subst j
    simpa [place,add,hi] using (bare (kind i) (kind x)).2
  simpa [place,add,hi,e] using (bare (kind i) (kind j)).1

end EfTwoArrivals

open EfTwoArrivals EfVacant in
theorem ef1_two_arrivals_spare_obstruction (n : ℕ) :
    ∃ u : Bag 5 → ℕ,
      (∀ d : S n, canSpare u base d) ∧
      (∀ x y d : S n, canSpare u (place x y) d ↔ x = d ∧ y = d) ∧
      (∀ d : S n, ∃ x y, canSpare u (place x y) d) ∧
      ∀ x y d i r s t : S n, canSpare u (place x y) d → i ≠ d →
        canSpare u (place r s) t → ¬meets (place x y i) (place r s t) := by
  refine ⟨score,fun _ i _ j => (bare (kind i) (kind j)).1,law,
    fun d => ⟨d,d,(law d d d).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro x y d i r s t w hi q
  obtain ⟨rfl,rfl⟩ := (law x y d).mp w
  obtain ⟨rh,sh⟩ := (law r s t).mp q
  subst t
  subst s
  simpa [place,add,hi] using separated (kind i) (kind r)

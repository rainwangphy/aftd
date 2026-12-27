import AFTD.Prelude

/-!
# ef1_four_no_surrogate

Topic: fair_division   Node: 9787b74f6451

Provenance: original. Related work: OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . The paper settles EF1 for three agents on three slots. This is an obstruction to using an identical profile to preserve the successful partitions of three observers on four slots, even if the spare may change. AFTD experiments 84194, 84199, 84202, 84205.

There exist three real-valued set functions on five items such that for every real-valued set function w on those items, there is a partition into four indexed bundles, possibly empty, which admits an injection of three copies of w into slots satisfying EF1 against all four slots, yet admits no such injection for the three original observers. EF1 means that the observer values the assigned bundle at least as highly as the rival, either directly or after deleting one item of their union from both bundles. The deletion may depend on the observer and rival.
-/

namespace EfSurrogate
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

abbrev Bag := Finset (Fin 5)
abbrev Slot := Fin 4
abbrev Agent := Fin 3
abbrev Profile := Agent → Bag → ℝ
def seats (v : Profile) (A : Slot → Bag) : Prop :=
  ∃ f : Agent → Slot, Function.Injective f ∧ ∀ i j,
    v i (A j) ≤ v i (A (f i)) ∨
    ∃ g ∈ A (f i) ∪ A j, v i ((A j).erase g) ≤ v i ((A (f i)).erase g)

def bag (x : ℕ) : Bag := univ.filter fun i => x.testBit i.val
def code (X : Bag) : ℕ :=
  (if 0 ∈ X then 1 else 0) + (if 1 ∈ X then 2 else 0) + (if 2 ∈ X then 4 else 0) +
  (if 3 ∈ X then 8 else 0) + (if 4 ∈ X then 16 else 0)
def del (x : ℕ) (i : Fin 5) := if x.testBit i.val then x - 2^i.val else x

lemma read (x : ℕ) (h : x < 32) : code (bag x) = x := by
  have check : ∀ i : Fin 32, code (bag i.val) = i.val := by decide +kernel
  exact check ⟨x,h⟩
lemma deleted (x : ℕ) (h : x < 32) (i : Fin 5) : bag (del x i) = (bag x).erase i := by
  have check : ∀ t : Fin 32, ∀ j k : Fin 5,
      (del t.val j).testBit k.val = true ↔ k ≠ j ∧ t.val.testBit k.val = true := by
    decide +kernel
  ext k
  simpa [bag] using check ⟨x,h⟩ i k
lemma small (x : ℕ) (h : x < 32) (i : Fin 5) : del x i < 32 := by
  unfold del
  split
  · exact lt_of_le_of_lt (Nat.sub_le _ _) h
  exact h

def boards : Fin 8 → Slot → ℕ :=
  ![![0,1,14,16],![0,1,6,24],![0,5,10,16],![0,2,13,16],
    ![0,1,2,28],![0,0,14,17],![0,0,3,28],![0,2,9,20]]
def board (t : Fin 8) (s : Slot) : Bag := bag (boards t s)
lemma bound : ∀ t i, boards t i < 32 := by decide +kernel
lemma cover (t : Fin 8) : ∀ g, ∃! s, g ∈ board t s := by
  have test : ∀ n : Fin 8, ∀ i : Fin 5, ∃ j : Slot, ∀ k, (boards n k).testBit i.val = true ↔ k = j := by
    decide +kernel
  intro g
  obtain ⟨s,hs⟩ := test t g
  simp only [board,bag,mem_filter,mem_univ,true_and,hs]
  exact ⟨s,rfl,fun _ h => h⟩

def tab (i : Agent) (x : ℕ) : ℕ :=
  (![[0, 2, 4, 10, 8, 10, 10, 10, 8, 5, 7, 10, 10, 10, 10, 10, 6, 10, 10, 10, 10, 10, 10, 10, 3, 10, 10, 10, 10, 10, 10, 10],[0, 4, 6, 10, 8, 10, 10, 10, 8, 7, 3, 10, 10, 10, 10, 10, 2, 10, 10, 10, 10, 10, 10, 10, 5, 10, 10, 10, 10, 10, 10, 10],[0, 6, 2, 10, 8, 10, 10, 10, 8, 3, 5, 10, 10, 10, 10, 10, 4, 10, 10, 10, 10, 10, 10, 10, 7, 10, 10, 10, 10, 10, 10, 10]] i : List ℕ).getD x 0
def rows (i : Agent) (X : Bag) : ℝ := tab i (code X)

def check (i : Agent) (x y : ℕ) : Bool :=
  decide (tab i y ≤ tab i x ∨ ∃ j : Fin 5, tab i (del y j) ≤ tab i (del x j))
def accepts (t : Fin 8) (i : Agent) (s : Slot) : Bool :=
  decide (∀ j, check i (boards t s) (boards t j) = true)

lemma cast_check (i : Agent) (x y : ℕ) (hx : x < 32) (hy : y < 32)
    (ok : rows i (bag y) ≤ rows i (bag x) ∨
      ∃ g ∈ bag x ∪ bag y, rows i ((bag y).erase g) ≤ rows i ((bag x).erase g)) :
    check i x y = true := by
  unfold check
  apply decide_eq_true
  rcases ok with h|⟨j,_,h⟩
  · exact Or.inl (by simpa only [rows,read _ hx,read _ hy,Nat.cast_le] using h)
  right
  refine ⟨j,?_⟩
  rw [← deleted _ hx,← deleted _ hy] at h
  simpa only [rows,read _ (small x hx j),read _ (small y hy j),Nat.cast_le] using h

lemma no_seats (t : Fin 8) : ¬ seats rows (board t) := by
  have no : ∀ n : Fin 8, ∀ a b c : Slot, a ≠ b → a ≠ c → b ≠ c →
      accepts n 0 a → accepts n 1 b → accepts n 2 c → False := by decide +kernel
  rintro ⟨f,hf,ok⟩
  have win (i : Agent) : accepts t i (f i) := by
    unfold accepts
    apply decide_eq_true
    exact fun j => cast_check _ _ _ (bound _ _) (bound _ _) (ok i j)
  exact no t _ _ _ (hf.ne (by decide : (0 : Agent) ≠ 1)) (hf.ne (by decide : (0 : Agent) ≠ 2))
      (hf.ne (by decide : (1 : Agent) ≠ 2)) (win 0) (win 1) (win 2)

def loss (r : ℕ → ℝ) (x y : ℕ) : Prop :=
  r x < r y ∧ ∀ i : Fin 5, r (del x i) < r (del y i)
def rest (r : ℕ → ℝ) (t : Fin 8) (s : Slot) := ∀ j, ¬ loss r (boards t s) (boards t j)
structure Trap where
  r : ℕ → ℝ
  stop : ∀ t : Fin 8, ∀ i j k : Slot, i ≠ j → i ≠ k → j ≠ k →
      rest r t i → rest r t j → rest r t k → False

lemma nowin (r : ℕ → ℝ) (x y : ℕ)
    (e : x = y ∨ ∃ i, del x i = del y i) : ¬ loss r x y := by
  intro l
  rcases e with rfl|⟨i,hi⟩
  · exact lt_irrefl _ l.1
  exact (l.2 i).ne (congrArg r hi)

lemma lookup (r : ℕ → ℝ) (x y a b : ℕ) (l : loss r x y)
    (e : (x = a ∧ y = b) ∨ ∃ i, del x i = a ∧ del y i = b) : r a < r b := by
  rcases e with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact l.1
  exact l.2 i
lemma success (w : Bag → ℝ) (x y : ℕ) (hx : x < 32) (hy : y < 32)
    (e : ¬ loss (w ∘ bag) x y) :
    w (bag y) ≤ w (bag x) ∨ ∃ g ∈ bag x ∪ bag y,
      w ((bag y).erase g) ≤ w ((bag x).erase g) := by
  by_contra! no
  apply e
  refine ⟨no.1, fun i => ?_⟩
  simp only [Function.comp_apply, deleted x hx, deleted y hy]
  by_cases h : i ∈ bag x ∪ bag y
  · exact no.2 i h
  simp only [mem_union, not_or] at h
  rw [erase_eq_of_notMem h.1, erase_eq_of_notMem h.2]
  exact no.1

lemma cases4 {P : Slot → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  exact d

lemma together (s : Trap) (t : Fin 8) (i j k : Slot) (f : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (hi : rest s.r t i) (hj : rest s.r t j) (hk : rest s.r t k) : False :=
  s.stop t i j k f.1 f.2.1 f.2.2 hi hj hk

lemma reject1 (s : Trap) (h0 : ¬ loss s.r 2 9) (h1 : ¬ loss s.r 2 20) (h2 : ¬ loss s.r 9 0) (h3 : ¬ loss s.r 9 2) (h4 : ¬ loss s.r 9 20) (h5 : ¬ loss s.r 20 0) (h6 : ¬ loss s.r 20 2) (h7 : ¬ loss s.r 20 9) : False := by
  apply together s 7 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact nowin s.r 2 2 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h3
    · exact nowin s.r 9 9 (by decide)
    · exact h4
  · unfold rest
    apply cases4
    · exact h5
    · exact h6
    · exact h7
    · exact nowin s.r 20 20 (by decide)
lemma reject3 (s : Trap) (h0 : ¬ loss s.r 0 14) (h1 : ¬ loss s.r 0 17) (h2 : ¬ loss s.r 14 0) (h3 : ¬ loss s.r 14 17) : False := by
  apply together s 5 0 1 2 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h2
    · exact nowin s.r 14 14 (by decide)
    · exact h3
lemma reject5 (s : Trap) (h0 : ¬ loss s.r 0 6) (h1 : ¬ loss s.r 0 24) (h2 : ¬ loss s.r 1 6) (h3 : ¬ loss s.r 1 24) (h4 : ¬ loss s.r 24 0) (h5 : ¬ loss s.r 24 1) (h6 : ¬ loss s.r 24 6) : False := by
  apply together s 1 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 1 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h2
    · exact h3
  · unfold rest
    apply cases4
    · exact h4
    · exact h5
    · exact h6
    · exact nowin s.r 24 24 (by decide)
lemma reject17 (s : Trap) (h0 : ¬ loss s.r 0 5) (h1 : ¬ loss s.r 0 10) (h2 : ¬ loss s.r 10 0) (h3 : ¬ loss s.r 10 5) (h4 : ¬ loss s.r 10 16) (h5 : ¬ loss s.r 16 5) (h6 : ¬ loss s.r 16 10) : False := by
  apply together s 2 0 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
    · exact nowin s.r 0 16 (by decide)
  · unfold rest
    apply cases4
    · exact h2
    · exact h3
    · exact nowin s.r 10 10 (by decide)
    · exact h4
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h5
    · exact h6
    · exact nowin s.r 16 16 (by decide)
lemma reject29 (s : Trap) (h0 : ¬ loss s.r 1 6) (h1 : ¬ loss s.r 1 24) (h2 : ¬ loss s.r 6 0) (h3 : ¬ loss s.r 6 1) (h4 : ¬ loss s.r 6 24) (h5 : ¬ loss s.r 24 0) (h6 : ¬ loss s.r 24 1) (h7 : ¬ loss s.r 24 6) : False := by
  apply together s 1 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h3
    · exact nowin s.r 6 6 (by decide)
    · exact h4
  · unfold rest
    apply cases4
    · exact h5
    · exact h6
    · exact h7
    · exact nowin s.r 24 24 (by decide)
lemma reject45 (s : Trap) (h0 : ¬ loss s.r 5 0) (h1 : ¬ loss s.r 5 10) (h2 : ¬ loss s.r 5 16) (h3 : ¬ loss s.r 10 0) (h4 : ¬ loss s.r 10 5) (h5 : ¬ loss s.r 10 16) (h6 : ¬ loss s.r 16 5) (h7 : ¬ loss s.r 16 10) : False := by
  apply together s 2 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact h0
    · exact nowin s.r 5 5 (by decide)
    · exact h1
    · exact h2
  · unfold rest
    apply cases4
    · exact h3
    · exact h4
    · exact nowin s.r 10 10 (by decide)
    · exact h5
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h6
    · exact h7
    · exact nowin s.r 16 16 (by decide)
lemma reject48 (s : Trap) (h0 : ¬ loss s.r 0 28) (h1 : ¬ loss s.r 1 2) (h2 : ¬ loss s.r 1 28) (h3 : ¬ loss s.r 2 1) (h4 : ¬ loss s.r 2 28) : False := by
  apply together s 4 0 1 2 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 1 (by decide)
    · exact nowin s.r 0 2 (by decide)
    · exact h0
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h1
    · exact h2
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact h3
    · exact nowin s.r 2 2 (by decide)
    · exact h4
lemma reject54 (s : Trap) (h0 : ¬ loss s.r 0 28) (h1 : ¬ loss s.r 1 2) (h2 : ¬ loss s.r 1 28) (h3 : ¬ loss s.r 28 0) (h4 : ¬ loss s.r 28 1) (h5 : ¬ loss s.r 28 2) : False := by
  apply together s 4 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 1 (by decide)
    · exact nowin s.r 0 2 (by decide)
    · exact h0
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h1
    · exact h2
  · unfold rest
    apply cases4
    · exact h3
    · exact h4
    · exact h5
    · exact nowin s.r 28 28 (by decide)
lemma reject66 (s : Trap) (h0 : ¬ loss s.r 0 9) (h1 : ¬ loss s.r 0 20) (h2 : ¬ loss s.r 2 9) (h3 : ¬ loss s.r 2 20) (h4 : ¬ loss s.r 20 0) (h5 : ¬ loss s.r 20 2) (h6 : ¬ loss s.r 20 9) : False := by
  apply together s 7 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 2 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact nowin s.r 2 2 (by decide)
    · exact h2
    · exact h3
  · unfold rest
    apply cases4
    · exact h4
    · exact h5
    · exact h6
    · exact nowin s.r 20 20 (by decide)
lemma reject67 (s : Trap) (h0 : ¬ loss s.r 1 2) (h1 : ¬ loss s.r 1 28) (h2 : ¬ loss s.r 2 1) (h3 : ¬ loss s.r 2 28) (h4 : ¬ loss s.r 28 0) (h5 : ¬ loss s.r 28 1) (h6 : ¬ loss s.r 28 2) : False := by
  apply together s 4 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact h2
    · exact nowin s.r 2 2 (by decide)
    · exact h3
  · unfold rest
    apply cases4
    · exact h4
    · exact h5
    · exact h6
    · exact nowin s.r 28 28 (by decide)
lemma reject74 (s : Trap) (h0 : ¬ loss s.r 0 13) (h1 : ¬ loss s.r 2 13) (h2 : ¬ loss s.r 2 16) (h3 : ¬ loss s.r 16 2) (h4 : ¬ loss s.r 16 13) : False := by
  apply together s 3 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 2 (by decide)
    · exact h0
    · exact nowin s.r 0 16 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact nowin s.r 2 2 (by decide)
    · exact h1
    · exact h2
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h3
    · exact h4
    · exact nowin s.r 16 16 (by decide)
lemma reject86 (s : Trap) (h0 : ¬ loss s.r 0 14) (h1 : ¬ loss s.r 0 17) (h2 : ¬ loss s.r 17 0) (h3 : ¬ loss s.r 17 14) : False := by
  apply together s 5 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h2
    · exact h3
    · exact nowin s.r 17 17 (by decide)
lemma reject87 (s : Trap) (h0 : ¬ loss s.r 2 13) (h1 : ¬ loss s.r 2 16) (h2 : ¬ loss s.r 13 0) (h3 : ¬ loss s.r 13 2) (h4 : ¬ loss s.r 13 16) (h5 : ¬ loss s.r 16 2) (h6 : ¬ loss s.r 16 13) : False := by
  apply together s 3 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 2 0 (by decide)
    · exact nowin s.r 2 2 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h3
    · exact nowin s.r 13 13 (by decide)
    · exact h4
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h5
    · exact h6
    · exact nowin s.r 16 16 (by decide)
lemma reject96 (s : Trap) (h0 : ¬ loss s.r 0 3) (h1 : ¬ loss s.r 0 28) (h2 : ¬ loss s.r 28 0) (h3 : ¬ loss s.r 28 3) : False := by
  apply together s 6 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h2
    · exact h3
    · exact nowin s.r 28 28 (by decide)
lemma reject106 (s : Trap) (h0 : ¬ loss s.r 0 3) (h1 : ¬ loss s.r 0 28) (h2 : ¬ loss s.r 3 0) (h3 : ¬ loss s.r 3 28) : False := by
  apply together s 6 0 1 2 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 0 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h2
    · exact nowin s.r 3 3 (by decide)
    · exact h3
lemma reject107 (s : Trap) (h0 : ¬ loss s.r 0 14) (h1 : ¬ loss s.r 1 14) (h2 : ¬ loss s.r 1 16) (h3 : ¬ loss s.r 16 1) (h4 : ¬ loss s.r 16 14) : False := by
  apply together s 0 0 1 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 1 (by decide)
    · exact h0
    · exact nowin s.r 0 16 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h1
    · exact h2
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h3
    · exact h4
    · exact nowin s.r 16 16 (by decide)
lemma reject113 (s : Trap) (h0 : ¬ loss s.r 0 14) (h1 : ¬ loss s.r 14 0) (h2 : ¬ loss s.r 14 1) (h3 : ¬ loss s.r 14 16) (h4 : ¬ loss s.r 16 1) (h5 : ¬ loss s.r 16 14) : False := by
  apply together s 0 0 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 0 0 (by decide)
    · exact nowin s.r 0 1 (by decide)
    · exact h0
    · exact nowin s.r 0 16 (by decide)
  · unfold rest
    apply cases4
    · exact h1
    · exact h2
    · exact nowin s.r 14 14 (by decide)
    · exact h3
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h4
    · exact h5
    · exact nowin s.r 16 16 (by decide)
lemma reject129 (s : Trap) (h0 : ¬ loss s.r 1 14) (h1 : ¬ loss s.r 1 16) (h2 : ¬ loss s.r 14 0) (h3 : ¬ loss s.r 14 1) (h4 : ¬ loss s.r 14 16) (h5 : ¬ loss s.r 16 1) (h6 : ¬ loss s.r 16 14) : False := by
  apply together s 0 1 2 3 (by decide)
  · unfold rest
    apply cases4
    · exact nowin s.r 1 0 (by decide)
    · exact nowin s.r 1 1 (by decide)
    · exact h0
    · exact h1
  · unfold rest
    apply cases4
    · exact h2
    · exact h3
    · exact nowin s.r 14 14 (by decide)
    · exact h4
  · unfold rest
    apply cases4
    · exact nowin s.r 16 0 (by decide)
    · exact h5
    · exact h6
    · exact nowin s.r 16 16 (by decide)

lemma derive0 (s : Trap) :
    (¬ (loss s.r 1 24)) → (¬ (s.r 0 < s.r 16)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → (¬ (loss s.r 24 6)) → (¬ (loss s.r 1 6)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (loss s.r 0 24) := fun w => u1 (lookup s.r 0 24 0 16 w (by decide))
  have u7 : loss s.r 0 6 := Classical.byContradiction (fun w => reject5 s w u6 u5 u0 u2 u3 u4)
  have u8 : s.r 0 < s.r 6 := Classical.byContradiction (fun w => w (lookup s.r 0 6 0 6 u7 (by decide)))
  have u9 : ¬ (loss s.r 6 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 6 0 6 0 w (by decide))) u8
  have u10 : ¬ (loss s.r 6 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 6 1 6 0 w (by decide))) u8
  have u11 : loss s.r 6 24 := Classical.byContradiction (fun w => reject29 s u5 u0 u9 u10 w u2 u3 u4)
  have u12 : ¬ (s.r 6 < s.r 16) := fun w => u1 (lt_trans u8 w)
  exact u12 (lookup s.r 6 24 6 16 u11 (by decide))

lemma derive1 (s : Trap) :
    (¬ (s.r 1 < s.r 10)) → (s.r 1 < s.r 16) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 1 16)) → (¬ (loss s.r 14 0)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (loss s.r 1 14) := fun w => u0 (lookup s.r 1 14 1 10 w (by decide))
  have u7 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 1 w (by decide))) u1
  have u8 : s.r 10 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u1)
  have u9 : ¬ (loss s.r 16 14) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 10 w (by decide))) u8
  exact reject129 s u6 u4 u5 u2 u3 u7 u9

lemma derive2 (s : Trap) :
    (¬ (s.r 0 < s.r 16)) → (¬ (loss s.r 24 6)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 14 0)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (loss s.r 1 6) := fun w => u7 (lookup s.r 1 6 1 2 w (by decide))
  have u11 : loss s.r 1 24 := Classical.byContradiction (fun w => derive0 s w u0 u8 u9 u1 u10)
  have u12 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lookup s.r 1 24 1 16 u11 (by decide)))
  have u13 : s.r 2 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u7)) u12)
  have u14 : ¬ (s.r 0 < s.r 2) := fun w => u0 (lt_trans w u13)
  have u15 : ¬ (loss s.r 0 10) := fun w => u14 (lookup s.r 0 10 0 2 w (by decide))
  have u16 : ¬ (loss s.r 1 16) := fun w => u0 (lookup s.r 1 16 0 16 w (by decide))
  have u17 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => derive1 s w u12 u3 u4 u16 u6)
  have u18 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u17
  have u19 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u12
  have u20 : ¬ (loss s.r 16 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 10 16 2 w (by decide))) u13
  have u21 : loss s.r 0 5 := Classical.byContradiction (fun w => reject17 s w u15 u5 u18 u2 u19 u20)
  have u22 : s.r 0 < s.r 5 := Classical.byContradiction (fun w => w (lookup s.r 0 5 0 5 u21 (by decide)))
  have u23 : ¬ (loss s.r 5 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 0 5 0 w (by decide))) u22
  have u24 : s.r 2 < s.r 5 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u14)) u22)
  have u25 : ¬ (loss s.r 5 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 10 5 2 w (by decide))) u24
  have u26 : ¬ (loss s.r 5 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 16 5 0 w (by decide))) u22
  exact reject45 s u23 u25 u26 u5 u18 u2 u19 u20

lemma derive3 (s : Trap) :
    (¬ (s.r 0 < s.r 2)) → (¬ (loss s.r 5 0)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 10 5)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 16 5)) → (¬ (loss s.r 16 10)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (loss s.r 0 10) := fun w => u0 (lookup s.r 0 10 0 2 w (by decide))
  have u8 : loss s.r 0 5 := Classical.byContradiction (fun w => reject17 s w u7 u2 u3 u4 u5 u6)
  have u9 : s.r 0 < s.r 5 := Classical.byContradiction (fun w => w (lookup s.r 0 5 0 5 u8 (by decide)))
  have u10 : s.r 2 < s.r 5 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u9)
  have u11 : ¬ (loss s.r 5 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 10 5 2 w (by decide))) u10
  have u12 : ¬ (loss s.r 5 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 16 5 0 w (by decide))) u9
  exact reject45 s u1 u11 u12 u2 u3 u4 u5 u6

lemma derive4 (s : Trap) :
    (¬ (s.r 2 < s.r 5)) → (¬ (loss s.r 2 16)) → (¬ (loss s.r 16 2)) → (s.r 2 < s.r 16) → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ (loss s.r 2 13) := fun w => u0 (lookup s.r 2 13 2 5 w (by decide))
  have u5 : s.r 5 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u3)
  have u6 : ¬ (loss s.r 16 13) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 13 16 5 w (by decide))) u5
  have u7 : loss s.r 0 13 := Classical.byContradiction (fun w => reject74 s w u4 u1 u2 u6)
  have u8 : s.r 0 < s.r 9 := Classical.byContradiction (fun w => w (lookup s.r 0 13 0 9 u7 (by decide)))
  have u9 : ¬ (loss s.r 13 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 13 0 9 0 w (by decide))) u8
  have u10 : s.r 0 < s.r 13 := Classical.byContradiction (fun w => w (lookup s.r 0 13 0 13 u7 (by decide)))
  have u11 : ¬ (loss s.r 13 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 13 16 13 0 w (by decide))) u10
  have u12 : loss s.r 13 2 := Classical.byContradiction (fun w => reject87 s u4 u1 u9 w u11 u2 u6)
  exact not_lt_of_ge (le_of_lt (lookup s.r 13 2 13 0 u12 (by decide))) u10

lemma derive5 (s : Trap) :
    (¬ (loss s.r 5 0)) → (¬ (loss s.r 16 5)) → (¬ (loss s.r 10 5)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 16 2)) → (s.r 2 < s.r 16) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (loss s.r 16 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 10 16 2 w (by decide))) u6
  have u8 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => derive3 s w u0 u4 u2 u3 u1 u7)
  have u9 : ¬ (loss s.r 2 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 16 2 0 w (by decide))) u8
  have u10 : s.r 2 < s.r 5 := Classical.byContradiction (fun w => derive4 s w u9 u5 u6)
  have u11 : ¬ (loss s.r 5 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 10 5 2 w (by decide))) u10
  have u12 : s.r 0 < s.r 5 := Classical.byContradiction (fun w => w (lt_trans u8 u10))
  have u13 : ¬ (loss s.r 5 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 16 5 0 w (by decide))) u12
  exact reject45 s u0 u11 u13 u4 u2 u3 u1 u7

lemma derive6 (s : Trap) :
    (s.r 1 < s.r 16) → (¬ (loss s.r 10 5)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 16 2)) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u0
  have u7 : s.r 2 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u5)) u0)
  have u8 : loss s.r 5 0 := Classical.byContradiction (fun w => derive5 s w u6 u1 u2 u3 u4 u7)
  have u9 : ¬ (s.r 0 < s.r 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 0 5 0 u8 (by decide))) w
  have u10 : ¬ (loss s.r 0 5) := fun w => u9 (lookup s.r 0 5 0 5 w (by decide))
  have u11 : ¬ (loss s.r 16 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 10 16 2 w (by decide))) u7
  have u12 : loss s.r 0 10 := Classical.byContradiction (fun w => reject17 s u10 w u3 u1 u2 u6 u11)
  have u13 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => w (lookup s.r 0 10 0 2 u12 (by decide)))
  have u14 : ¬ (s.r 2 < s.r 5) := fun w => u9 (lt_trans u13 w)
  have u15 : ¬ (loss s.r 2 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 16 2 0 w (by decide))) u13
  exact derive4 s u14 u15 u4 u7

lemma derive7 (s : Trap) :
    (¬ (s.r 6 < s.r 16)) → (¬ (loss s.r 1 24)) → (¬ (loss s.r 1 6)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → (¬ (loss s.r 24 6)) → (s.r 0 < s.r 16) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.r 0 < s.r 6 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u6)
  have u8 : ¬ (loss s.r 6 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 6 1 6 0 w (by decide))) u7
  have u9 : ¬ (loss s.r 6 24) := fun w => u0 (lookup s.r 6 24 6 16 w (by decide))
  have u10 : loss s.r 6 0 := Classical.byContradiction (fun w => reject29 s u2 u1 w u8 u9 u3 u4 u5)
  exact not_lt_of_ge (le_of_lt (lookup s.r 6 0 6 0 u10 (by decide))) u7

lemma derive8 (s : Trap) :
    (¬ (s.r 1 < s.r 16)) → (s.r 0 < s.r 16) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 14 0)) → (¬ (loss s.r 1 6)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → (¬ (loss s.r 24 6)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (loss s.r 1 24) := fun w => u0 (lookup s.r 1 24 1 16 w (by decide))
  have u10 : s.r 6 < s.r 16 := Classical.byContradiction (fun w => derive7 s w u9 u5 u6 u7 u8 u1)
  have u11 : ¬ (s.r 1 < s.r 6) := fun w => u0 (lt_trans w u10)
  have u12 : ¬ (loss s.r 1 14) := fun w => u11 (lookup s.r 1 14 1 6 w (by decide))
  have u13 : ¬ (loss s.r 1 16) := fun w => u0 (lookup s.r 1 16 1 16 w (by decide))
  have u14 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 0 w (by decide))) u1
  have u15 : ¬ (loss s.r 16 14) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 6 w (by decide))) u10
  exact reject129 s u12 u13 u4 u2 u3 u14 u15

lemma derive9 (s : Trap) :
    (s.r 0 < s.r 1) → (¬ (loss s.r 2 1)) → (¬ (loss s.r 10 0)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 14 0)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 2 28)) → (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have u14 : ¬ (loss s.r 1 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 2 1 0 w (by decide))) u0
  have u15 : loss s.r 1 28 := Classical.byContradiction (fun w => reject67 s u14 w u1 u10 u11 u12 u13)
  have u16 : s.r 1 < s.r 24 := Classical.byContradiction (fun w => w (lookup s.r 1 28 1 24 u15 (by decide)))
  have u17 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u3)) u16)
  have u18 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u17
  have u19 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive2 s w u18 u9 u4 u5 u2 u6 u3 u7 u8)
  have u20 : ¬ (loss s.r 1 6) := fun w => u3 (lookup s.r 1 6 1 2 w (by decide))
  have u21 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => derive8 s w u19 u4 u5 u6 u20 u7 u8 u18)
  have u22 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u19
  have u23 : loss s.r 10 5 := Classical.byContradiction (fun w => derive6 s u21 w u9 u2 u22 u3)
  have u24 : ¬ (loss s.r 1 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 16 1 0 w (by decide))) u0
  have u25 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => derive1 s w u21 u4 u5 u24 u6)
  exact not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 u23 (by decide))) u25

lemma derive10 (s : Trap) :
    (¬ (s.r 0 < s.r 1)) → (¬ (loss s.r 14 1)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 14 0)) → (s.r 0 < s.r 24) → (s.r 0 < s.r 10) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (s.r 0 < s.r 2) := fun w => not_lt_of_ge (le_trans (not_lt.mp u2) (not_lt.mp u0)) w
  have u8 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u7)) u5)
  have u9 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u8
  have u10 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u6
  have u11 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u6
  have u12 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u5
  have u13 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u5
  have u14 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive2 s w u9 u10 u1 u3 u11 u4 u2 u12 u13)
  have u15 : ¬ (loss s.r 1 6) := fun w => u2 (lookup s.r 1 6 1 2 w (by decide))
  have u16 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => derive8 s w u14 u1 u3 u4 u15 u12 u13 u9)
  have u17 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u6)
  have u18 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u17
  have u19 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u14
  exact derive6 s u16 u18 u10 u11 u19 u2

lemma derive11 (s : Trap) :
    (s.r 1 < s.r 16) → (¬ (loss s.r 16 2)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 10 16)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 1 16)) → (¬ (loss s.r 14 0)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : loss s.r 10 5 := Classical.byContradiction (fun w => derive6 s u0 w u3 u2 u1 u4)
  have u10 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => derive1 s w u0 u5 u6 u7 u8)
  exact not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 u9 (by decide))) u10

lemma derive12 (s : Trap) :
    (¬ (s.r 2 < s.r 24)) → (¬ (loss s.r 10 0)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 14 0)) → (¬ (loss s.r 10 16)) → (s.r 0 < s.r 1) → (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → (s.r 0 < s.r 24) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u11)
  have u13 : ¬ (loss s.r 2 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 1 2 0 w (by decide))) u12
  have u14 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u11
  have u15 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u11
  have u16 : ¬ (loss s.r 2 28) := fun w => u0 (lookup s.r 2 28 2 24 w (by decide))
  exact derive9 s u7 u13 u1 u2 u3 u4 u5 u14 u15 u6 u16 u8 u9 u10

lemma derive13 (s : Trap) :
    (loss s.r 0 14) → (¬ (loss s.r 28 0)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → (s.r 0 < s.r 24) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : s.r 0 < s.r 10 := Classical.byContradiction (fun w => w (lookup s.r 0 14 0 10 u0 (by decide)))
  have u7 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u6
  have u8 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => w (lookup s.r 0 14 0 14 u0 (by decide)))
  have u9 : ¬ (loss s.r 14 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 1 14 0 w (by decide))) u8
  have u10 : ¬ (loss s.r 14 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 16 14 0 w (by decide))) u8
  have u11 : ¬ (loss s.r 14 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 0 14 0 w (by decide))) u8
  have u12 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u6
  have u13 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => derive10 s w u9 u2 u10 u11 u5 u6)
  have u14 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => derive12 s w u7 u2 u9 u10 u11 u12 u13 u1 u3 u4 u5)
  have u15 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u14
  have u16 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u5
  have u17 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u5
  have u18 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive2 s w u15 u12 u9 u10 u7 u11 u2 u16 u17)
  have u19 : ¬ (loss s.r 1 6) := fun w => u2 (lookup s.r 1 6 1 2 w (by decide))
  have u20 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => derive8 s w u18 u9 u10 u11 u19 u16 u17 u15)
  have u21 : ¬ (loss s.r 1 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 16 1 0 w (by decide))) u13
  have u22 : loss s.r 16 2 := Classical.byContradiction (fun w => derive11 s u20 w u7 u12 u2 u9 u10 u21 u11)
  exact not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 u22 (by decide))) u18

lemma derive14 (s : Trap) :
    (s.r 1 < s.r 16) → (¬ (loss s.r 14 1)) → (¬ (loss s.r 10 16)) → (¬ (loss s.r 14 16)) → (¬ (loss s.r 10 0)) → (¬ (loss s.r 14 0)) → (¬ (s.r 1 < s.r 2)) → (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → (s.r 0 < s.r 24) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : ¬ (loss s.r 0 14) := fun w => derive13 s w u7 u6 u8 u9 u10
  have u12 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 1 w (by decide))) u0
  have u13 : loss s.r 16 14 := Classical.byContradiction (fun w => reject113 s u11 u5 u1 u3 u12 w)
  have u14 : ¬ (s.r 10 < s.r 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 10 u13 (by decide))) w
  have u15 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u14) (not_lt.mp w)) u0)
  have u16 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u15
  have u17 : loss s.r 16 2 := Classical.byContradiction (fun w => derive6 s u0 u16 u2 u4 w u6)
  have u18 : ¬ (s.r 14 < s.r 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 14 u13 (by decide))) w
  have u19 : ¬ (loss s.r 14 17) := fun w => u18 (lookup s.r 14 17 14 16 w (by decide))
  have u20 : loss s.r 0 17 := Classical.byContradiction (fun w => reject3 s u11 w u5 u19)
  have u21 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => w (lookup s.r 0 17 0 1 u20 (by decide)))
  have u22 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => derive12 s w u4 u6 u1 u3 u5 u2 u21 u7 u8 u9 u10)
  have u23 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u22
  have u24 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u10
  have u25 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u10
  have u26 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive2 s w u23 u2 u1 u3 u4 u5 u6 u24 u25)
  exact not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 u17 (by decide))) u26

lemma derive15 (s : Trap) :
    (s.r 0 < s.r 16) → (¬ (s.r 0 < s.r 14)) → (¬ (loss s.r 0 14)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (loss s.r 1 14) := fun w => u1 (lookup s.r 1 14 0 14 w (by decide))
  have u4 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 0 w (by decide))) u0
  have u5 : ¬ (loss s.r 16 14) := fun w => u1 (lookup s.r 16 14 0 14 w (by decide))
  have u6 : loss s.r 1 16 := Classical.byContradiction (fun w => reject107 s u2 u3 w u4 u5)
  have u7 : ¬ (loss s.r 17 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 17 0 16 0 w (by decide))) u0
  have u8 : s.r 14 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u0)
  have u9 : ¬ (loss s.r 17 14) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 17 14 16 14 w (by decide))) u8
  have u10 : loss s.r 0 17 := Classical.byContradiction (fun w => reject86 s u2 w u7 u9)
  have u11 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => w (lookup s.r 0 17 0 1 u10 (by decide)))
  exact not_lt_of_ge (le_of_lt (lookup s.r 1 16 1 0 u6 (by decide))) u11

lemma derive16 (s : Trap) :
    (¬ (s.r 2 < s.r 24)) → (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → (¬ (s.r 1 < s.r 2)) → (s.r 0 < s.r 24) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u5)
  have u7 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u4) (not_lt.mp w)) u6)
  have u8 : ¬ (loss s.r 1 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 2 1 0 w (by decide))) u7
  have u9 : ¬ (s.r 1 < s.r 24) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u4)) w
  have u10 : ¬ (loss s.r 1 28) := fun w => u9 (lookup s.r 1 28 1 24 w (by decide))
  have u11 : ¬ (loss s.r 2 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 1 2 0 w (by decide))) u6
  have u12 : ¬ (loss s.r 2 28) := fun w => u0 (lookup s.r 2 28 2 24 w (by decide))
  exact reject67 s u8 u10 u11 u12 u1 u2 u3

lemma derive17 (s : Trap) :
    (¬ (s.r 0 < s.r 14)) → (¬ (loss s.r 16 1)) → (¬ (loss s.r 1 16)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (loss s.r 0 14) := fun w => u0 (lookup s.r 0 14 0 14 w (by decide))
  have u4 : ¬ (loss s.r 1 14) := fun w => u0 (lookup s.r 1 14 0 14 w (by decide))
  have u5 : ¬ (loss s.r 16 14) := fun w => u0 (lookup s.r 16 14 0 14 w (by decide))
  exact reject107 s u3 u4 u2 u1 u5

lemma derive18 (s : Trap) :
    (loss s.r 1 24) → (s.r 0 < s.r 1) → (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 28 2)) → (s.r 0 < s.r 24) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lookup s.r 1 24 1 16 u0 (by decide)))
  have u8 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 1 w (by decide))) u7
  have u9 : ¬ (loss s.r 1 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 16 1 0 w (by decide))) u1
  have u10 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => derive17 s w u8 u9)
  have u11 : ¬ (loss s.r 14 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 1 14 0 w (by decide))) u10
  have u12 : ¬ (loss s.r 14 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 16 14 0 w (by decide))) u10
  have u13 : s.r 1 < s.r 8 := Classical.byContradiction (fun w => w (lookup s.r 1 24 1 8 u0 (by decide)))
  have u14 : s.r 0 < s.r 8 := Classical.byContradiction (fun w => w (lt_trans u1 u13))
  have u15 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 8 0 w (by decide))) u14
  have u16 : ¬ (loss s.r 14 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 0 14 0 w (by decide))) u10
  have u17 : loss s.r 10 16 := Classical.byContradiction (fun w => derive14 s u7 u11 w u12 u15 u16 u6 u2 u3 u4 u5)
  have u18 : ¬ (loss s.r 0 14) := fun w => derive13 s w u2 u6 u3 u4 u5
  have u19 : loss s.r 16 14 := Classical.byContradiction (fun w => reject113 s u18 u16 u11 u12 u8 w)
  have u20 : ¬ (s.r 10 < s.r 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 10 u19 (by decide))) w
  exact u20 (lookup s.r 10 16 10 16 u17 (by decide))

lemma derive19 (s : Trap) :
    (¬ (loss s.r 1 24)) → (¬ (loss s.r 0 14)) → (¬ (loss s.r 1 6)) → (¬ (loss s.r 24 0)) → (¬ (loss s.r 24 1)) → (¬ (loss s.r 24 6)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive0 s u0 w u3 u4 u5 u2)
  have u7 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => derive15 s u6 w u1)
  have u8 : ¬ (loss s.r 14 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 0 14 0 w (by decide))) u7
  have u9 : ¬ (loss s.r 14 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 1 14 0 w (by decide))) u7
  have u10 : ¬ (loss s.r 14 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 16 14 0 w (by decide))) u7
  have u11 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 0 w (by decide))) u6
  have u12 : s.r 6 < s.r 16 := Classical.byContradiction (fun w => derive7 s w u0 u2 u3 u4 u5 u6)
  have u13 : ¬ (loss s.r 16 14) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 6 w (by decide))) u12
  exact reject113 s u1 u8 u9 u10 u11 u13

lemma derive20 (s : Trap) :
    (s.r 0 < s.r 14) → (¬ (loss s.r 0 14)) → (¬ (loss s.r 16 1)) → (¬ (loss s.r 0 17)) → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ (loss s.r 14 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 0 14 0 w (by decide))) u0
  have u5 : ¬ (loss s.r 14 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 1 14 0 w (by decide))) u0
  have u6 : ¬ (loss s.r 14 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 16 14 0 w (by decide))) u0
  have u7 : loss s.r 16 14 := Classical.byContradiction (fun w => reject113 s u1 u4 u5 u6 u2 w)
  have u8 : ¬ (s.r 14 < s.r 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 14 u7 (by decide))) w
  have u9 : ¬ (loss s.r 14 17) := fun w => u8 (lookup s.r 14 17 14 16 w (by decide))
  exact reject3 s u1 u3 u4 u9

lemma derive21 (s : Trap) :
    (loss s.r 0 28) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1
  have u2 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => w (lookup s.r 0 28 0 28 u0 (by decide)))
  have u3 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u2
  have u4 : ¬ (loss s.r 28 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 1 28 0 w (by decide))) u2
  have u5 : ¬ (loss s.r 28 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 2 28 0 w (by decide))) u2
  have u6 : s.r 0 < s.r 24 := Classical.byContradiction (fun w => w (lookup s.r 0 28 0 24 u0 (by decide)))
  have u7 : ¬ (loss s.r 0 14) := fun w => derive13 s w u3 u1 u4 u5 u6
  have u8 : ¬ (loss s.r 1 6) := fun w => u1 (lookup s.r 1 6 1 2 w (by decide))
  have u9 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u6
  have u10 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u6
  have u11 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => derive16 s w u3 u4 u5 u1 u6)
  have u12 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u11
  have u13 : loss s.r 1 24 := Classical.byContradiction (fun w => derive19 s w u7 u8 u9 u10 u12)
  have u14 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lookup s.r 1 24 1 16 u13 (by decide)))
  have u15 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 1 w (by decide))) u14
  have u16 : ¬ (s.r 0 < s.r 1) := fun w => derive18 s u13 w u3 u4 u5 u6 u1
  have u17 : ¬ (loss s.r 0 17) := fun w => u16 (lookup s.r 0 17 0 1 w (by decide))
  have u18 : ¬ (s.r 0 < s.r 14) := fun w => derive20 s w u7 u15 u17
  have u19 : loss s.r 1 16 := Classical.byContradiction (fun w => derive17 s u18 u15 w)
  have u20 : ¬ (s.r 0 < s.r 16) := fun w => derive15 s w u18 u7
  exact u20 (lookup s.r 1 16 0 16 u19 (by decide))

lemma derive22 (s : Trap) :
    (¬ (s.r 2 < s.r 24)) → (¬ (loss s.r 2 1)) → (¬ (loss s.r 1 2)) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ (loss s.r 0 28) := fun w => derive21 s w u3
  have u5 : ¬ (loss s.r 2 28) := fun w => u0 (lookup s.r 2 28 2 24 w (by decide))
  have u6 : loss s.r 1 28 := Classical.byContradiction (fun w => reject48 s u4 u2 w u1 u5)
  have u7 : ¬ (s.r 1 < s.r 24) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u3)) w
  exact u7 (lookup s.r 1 28 1 24 u6 (by decide))

lemma derive23 (s : Trap) :
    (¬ (loss s.r 28 0)) → (¬ (loss s.r 28 1)) → (¬ (loss s.r 1 2)) → (¬ (loss s.r 0 28)) → (¬ (loss s.r 2 1)) → (¬ (loss s.r 0 3)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : loss s.r 28 3 := Classical.byContradiction (fun w => reject96 s u5 u3 u0 w)
  have u7 : ¬ (s.r 1 < s.r 28) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 3 28 1 u6 (by decide))) w
  have u8 : ¬ (loss s.r 1 28) := fun w => u7 (lookup s.r 1 28 1 28 w (by decide))
  have u9 : loss s.r 28 2 := Classical.byContradiction (fun w => reject54 s u3 u2 u8 u0 u1 w)
  have u10 : loss s.r 2 28 := Classical.byContradiction (fun w => reject48 s u3 u2 u8 u4 w)
  have u11 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => w (lookup s.r 2 28 0 28 u10 (by decide)))
  exact not_lt_of_ge (le_of_lt (lookup s.r 28 2 28 0 u9 (by decide))) u11

lemma derive24 (s : Trap) :
    (¬ (s.r 0 < s.r 28)) → (¬ (loss s.r 1 2)) → (¬ (loss s.r 2 1)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (loss s.r 0 28) := fun w => u0 (lookup s.r 0 28 0 28 w (by decide))
  have u4 : ¬ (loss s.r 1 28) := fun w => u0 (lookup s.r 1 28 0 28 w (by decide))
  have u5 : ¬ (loss s.r 2 28) := fun w => u0 (lookup s.r 2 28 0 28 w (by decide))
  exact reject48 s u3 u1 u4 u2 u5

lemma derive25 (s : Trap) :
    (¬ (s.r 0 < s.r 1)) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1
  have u2 : ¬ (s.r 0 < s.r 2) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u0)) w
  have u3 : ¬ (loss s.r 1 2) := fun w => u2 (lookup s.r 1 2 0 2 w (by decide))
  have u4 : ¬ (loss s.r 2 1) := fun w => u0 (lookup s.r 2 1 0 1 w (by decide))
  have u5 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => derive24 s w u3 u4)
  have u6 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u5
  have u7 : ¬ (loss s.r 28 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 1 28 0 w (by decide))) u5
  have u8 : ¬ (loss s.r 0 28) := fun w => derive21 s w u1
  have u9 : ¬ (loss s.r 0 3) := fun w => u0 (lookup s.r 0 3 0 1 w (by decide))
  exact derive23 s u6 u7 u3 u8 u4 u9

lemma derive26 (s : Trap) :
    (¬ (loss s.r 2 1)) → (¬ (s.r 1 < s.r 2)) → False := by
  intro u0 u1
  have u2 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => derive25 s w u1)
  have u3 : ¬ (loss s.r 1 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 2 1 0 w (by decide))) u2
  have u4 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => derive24 s w u3 u0)
  have u5 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u4
  have u6 : ¬ (loss s.r 28 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 1 28 0 w (by decide))) u4
  have u7 : ¬ (loss s.r 28 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 2 28 0 w (by decide))) u4
  have u8 : ¬ (loss s.r 0 28) := fun w => derive21 s w u1
  have u9 : loss s.r 1 28 := Classical.byContradiction (fun w => reject54 s u8 u3 w u5 u6 u7)
  have u10 : s.r 1 < s.r 24 := Classical.byContradiction (fun w => w (lookup s.r 1 28 1 24 u9 (by decide)))
  have u11 : s.r 0 < s.r 24 := Classical.byContradiction (fun w => w (lt_trans u2 u10))
  have u12 : ¬ (loss s.r 1 24) := fun w => derive18 s w u2 u5 u6 u7 u11 u1
  have u13 : ¬ (loss s.r 0 14) := fun w => derive13 s w u5 u1 u6 u7 u11
  have u14 : ¬ (loss s.r 1 6) := fun w => u1 (lookup s.r 1 6 1 2 w (by decide))
  have u15 : ¬ (loss s.r 24 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 0 24 0 w (by decide))) u11
  have u16 : ¬ (loss s.r 24 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 1 24 0 w (by decide))) u11
  have u17 : s.r 2 < s.r 24 := Classical.byContradiction (fun w => derive22 s w u0 u3 u1)
  have u18 : ¬ (loss s.r 24 6) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 24 6 24 2 w (by decide))) u17
  exact derive19 s u12 u13 u14 u15 u16 u18

lemma derive27 (s : Trap) :
    (¬ (s.r 1 < s.r 2)) → False := by
  intro u0
  have u1 : loss s.r 2 1 := Classical.byContradiction (fun w => derive26 s w u0)
  have u2 : ¬ (s.r 0 < s.r 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 1 2 0 u1 (by decide))) w
  have u3 : ¬ (loss s.r 0 3) := fun w => u2 (lookup s.r 0 3 0 2 w (by decide))
  have u4 : ¬ (loss s.r 0 28) := fun w => derive21 s w u0
  have u5 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => derive25 s w u0)
  have u6 : ¬ (loss s.r 3 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 3 0 1 0 w (by decide))) u5
  have u7 : loss s.r 3 28 := Classical.byContradiction (fun w => reject106 s u3 u4 u6 w)
  have u8 : s.r 1 < s.r 28 := Classical.byContradiction (fun w => w (lookup s.r 3 28 1 28 u7 (by decide)))
  have u9 : ¬ (loss s.r 28 3) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 3 28 1 w (by decide))) u8
  have u10 : loss s.r 28 0 := Classical.byContradiction (fun w => reject96 s u3 u4 w u9)
  have u11 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => w (lt_trans u5 u8))
  exact not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 u10 (by decide))) u11

lemma derive28 (s : Trap) :
    (loss s.r 2 1) → False := by
  intro u0
  have u1 : s.r 0 < s.r 1 := Classical.byContradiction (fun w => w (lookup s.r 2 1 0 1 u0 (by decide)))
  have u2 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u3 : ¬ (s.r 0 < s.r 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 1 2 0 u0 (by decide))) w
  exact u3 (lt_trans u1 u2)

lemma derive29 (s : Trap) :
    (¬ (s.r 0 < s.r 16)) → (¬ (loss s.r 20 0)) → (¬ (loss s.r 20 2)) → (¬ (loss s.r 20 9)) → (s.r 0 < s.r 2) → False := by
  intro u0 u1 u2 u3 u4
  have u5 : ¬ (loss s.r 2 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 1 2 0 w (by decide))) u4
  have u6 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive26 s u5 w)
  have u7 : ¬ (loss s.r 2 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 9 2 1 w (by decide))) u6
  have u8 : ¬ (s.r 2 < s.r 16) := fun w => u0 (lt_trans u4 w)
  have u9 : ¬ (loss s.r 2 20) := fun w => u8 (lookup s.r 2 20 2 16 w (by decide))
  have u10 : ¬ (loss s.r 0 20) := fun w => u0 (lookup s.r 0 20 0 16 w (by decide))
  have u11 : loss s.r 0 9 := Classical.byContradiction (fun w => reject66 s w u10 u7 u9 u1 u2 u3)
  have u12 : s.r 0 < s.r 9 := Classical.byContradiction (fun w => w (lookup s.r 0 9 0 9 u11 (by decide)))
  have u13 : ¬ (loss s.r 9 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 0 9 0 w (by decide))) u12
  have u14 : ¬ (loss s.r 9 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 2 9 0 w (by decide))) u12
  have u15 : ¬ (s.r 9 < s.r 16) := fun w => u0 (lt_trans u12 w)
  have u16 : ¬ (loss s.r 9 20) := fun w => u15 (lookup s.r 9 20 9 16 w (by decide))
  exact reject1 s u7 u9 u13 u14 u16 u1 u2 u3

lemma derive30 (s : Trap) :
    (s.r 0 < s.r 9) → (¬ (s.r 2 < s.r 16)) → (¬ (loss s.r 16 2)) → (¬ (loss s.r 2 16)) → (¬ (loss s.r 20 0)) → (¬ (loss s.r 20 2)) → (¬ (loss s.r 20 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u8 : ¬ (loss s.r 2 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 9 2 1 w (by decide))) u7
  have u9 : ¬ (loss s.r 2 20) := fun w => u1 (lookup s.r 2 20 2 16 w (by decide))
  have u10 : ¬ (loss s.r 9 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 0 9 0 w (by decide))) u0
  have u11 : ¬ (loss s.r 9 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 2 9 0 w (by decide))) u0
  have u12 : loss s.r 9 20 := Classical.byContradiction (fun w => reject1 s u8 u9 u10 u11 w u4 u5 u6)
  have u13 : s.r 9 < s.r 16 := Classical.byContradiction (fun w => w (lookup s.r 9 20 9 16 u12 (by decide)))
  have u14 : ¬ (s.r 2 < s.r 9) := fun w => u1 (lt_trans w u13)
  have u15 : ¬ (loss s.r 2 13) := fun w => u14 (lookup s.r 2 13 2 9 w (by decide))
  have u16 : ¬ (loss s.r 13 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 13 0 9 0 w (by decide))) u0
  have u17 : ¬ (loss s.r 16 13) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 13 16 9 w (by decide))) u13
  have u18 : loss s.r 0 13 := Classical.byContradiction (fun w => reject74 s w u15 u3 u2 u17)
  have u19 : s.r 0 < s.r 13 := Classical.byContradiction (fun w => w (lookup s.r 0 13 0 13 u18 (by decide)))
  have u20 : ¬ (loss s.r 13 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 13 16 13 0 w (by decide))) u19
  have u21 : loss s.r 13 2 := Classical.byContradiction (fun w => reject87 s u15 u3 u16 w u20 u2 u17)
  exact not_lt_of_ge (le_of_lt (lookup s.r 13 2 13 0 u21 (by decide))) u19

lemma derive31 (s : Trap) :
    (¬ (s.r 2 < s.r 16)) → (s.r 0 < s.r 16) → (¬ (loss s.r 2 16)) → (¬ (loss s.r 20 0)) → (¬ (loss s.r 20 2)) → (¬ (loss s.r 20 9)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u1
  have u7 : ¬ (s.r 0 < s.r 9) := fun w => derive30 s w u0 u6 u2 u3 u4 u5
  have u8 : ¬ (loss s.r 0 13) := fun w => u7 (lookup s.r 0 13 0 9 w (by decide))
  have u9 : s.r 9 < s.r 16 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u7)) u1)
  have u10 : ¬ (loss s.r 16 13) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 13 16 9 w (by decide))) u9
  have u11 : loss s.r 2 13 := Classical.byContradiction (fun w => reject74 s u8 w u2 u6 u10)
  have u12 : ¬ (s.r 2 < s.r 9) := fun w => u0 (lt_trans w u9)
  exact u12 (lookup s.r 2 13 2 9 u11 (by decide))

lemma derive32 (s : Trap) :
    (¬ (s.r 10 < s.r 16)) → (¬ (loss s.r 5 0)) → (¬ (loss s.r 10 5)) → (s.r 2 < s.r 16) → (s.r 0 < s.r 16) → False := by
  intro u0 u1 u2 u3 u4
  have u5 : s.r 0 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u4)
  have u6 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u5
  have u7 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u5
  have u8 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u4
  have u9 : loss s.r 16 5 := Classical.byContradiction (fun w => derive5 s u1 w u2 u6 u7 u8 u3)
  have u10 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u11 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lt_trans u10 u3))
  exact not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 u9 (by decide))) u11

lemma derive33 (s : Trap) :
    (s.r 1 < s.r 20) → (s.r 0 < s.r 1) → False := by
  intro u0 u1
  have u2 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u3 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => w (lt_trans u1 u2))
  have u4 : ¬ (loss s.r 2 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 16 2 0 w (by decide))) u3
  have u5 : s.r 0 < s.r 20 := Classical.byContradiction (fun w => w (lt_trans u1 u0))
  have u6 : ¬ (loss s.r 20 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 0 20 0 w (by decide))) u5
  have u7 : ¬ (loss s.r 20 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 2 20 0 w (by decide))) u5
  have u8 : ¬ (loss s.r 20 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 9 20 1 w (by decide))) u0
  have u9 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive29 s w u6 u7 u8 u3)
  have u10 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u9
  have u11 : s.r 2 < s.r 16 := Classical.byContradiction (fun w => derive31 s w u9 u4 u6 u7 u8)
  have u12 : s.r 2 < s.r 5 := Classical.byContradiction (fun w => derive4 s w u4 u10 u11)
  have u13 : s.r 0 < s.r 5 := Classical.byContradiction (fun w => w (lt_trans u3 u12))
  have u14 : ¬ (loss s.r 5 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 0 5 0 w (by decide))) u13
  have u15 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lt_trans u2 u11))
  have u16 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u15
  have u17 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 0 w (by decide))) u9
  have u18 : ¬ (loss s.r 1 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 16 1 0 w (by decide))) u1
  have u19 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => derive17 s w u17 u18)
  have u20 : ¬ (loss s.r 14 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 1 14 0 w (by decide))) u19
  have u21 : ¬ (loss s.r 14 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 16 14 0 w (by decide))) u19
  have u22 : ¬ (loss s.r 14 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 14 0 14 0 w (by decide))) u19
  have u23 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => derive1 s w u15 u20 u21 u18 u22)
  have u24 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u23
  have u25 : s.r 10 < s.r 16 := Classical.byContradiction (fun w => derive32 s w u14 u24 u11 u9)
  have u26 : ¬ (loss s.r 16 14) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 14 16 10 w (by decide))) u25
  have u27 : loss s.r 0 14 := Classical.byContradiction (fun w => reject113 s w u22 u20 u21 u17 u26)
  have u28 : s.r 0 < s.r 10 := Classical.byContradiction (fun w => w (lookup s.r 0 14 0 10 u27 (by decide)))
  have u29 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u28
  have u30 : loss s.r 10 16 := Classical.byContradiction (fun w => derive5 s u14 u16 u24 w u29 u10 u11)
  exact not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 u30 (by decide))) u28

lemma derive34 (s : Trap) :
    (s.r 0 < s.r 1) → False := by
  intro u0
  have u1 : ¬ (loss s.r 1 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 1 2 1 0 w (by decide))) u0
  have u2 : ¬ (s.r 1 < s.r 20) := fun w => derive33 s w u0
  have u3 : ¬ (loss s.r 1 28) := fun w => u2 (lookup s.r 1 28 1 20 w (by decide))
  have u4 : ¬ (loss s.r 2 1) := fun w => derive28 s w
  have u5 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u6 : ¬ (s.r 2 < s.r 20) := fun w => u2 (lt_trans u5 w)
  have u7 : ¬ (loss s.r 2 28) := fun w => u6 (lookup s.r 2 28 2 20 w (by decide))
  have u8 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => derive24 s w u1 u4)
  have u9 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u8
  have u10 : ¬ (loss s.r 28 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 2 28 0 w (by decide))) u8
  have u11 : loss s.r 28 1 := Classical.byContradiction (fun w => reject67 s u1 u3 u4 u7 u9 w u10)
  exact not_lt_of_ge (le_of_lt (lookup s.r 28 1 28 0 u11 (by decide))) u8

lemma derive35 (s : Trap) :
    (¬ (loss s.r 0 28)) → (s.r 0 < s.r 2) → False := by
  intro u0 u1
  have u2 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u3 : ¬ (loss s.r 0 3) := fun w => u2 (lookup s.r 0 3 0 1 w (by decide))
  have u4 : ¬ (loss s.r 3 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 3 0 2 0 w (by decide))) u1
  have u5 : loss s.r 3 28 := Classical.byContradiction (fun w => reject106 s u3 u0 u4 w)
  have u6 : s.r 2 < s.r 28 := Classical.byContradiction (fun w => w (lookup s.r 3 28 2 28 u5 (by decide)))
  have u7 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => w (lt_trans u1 u6))
  have u8 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u7
  have u9 : s.r 1 < s.r 28 := Classical.byContradiction (fun w => w (lookup s.r 3 28 1 28 u5 (by decide)))
  have u10 : ¬ (loss s.r 28 3) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 3 28 1 w (by decide))) u9
  exact reject96 s u3 u0 u8 u10

lemma derive36 (s : Trap) :
    (s.r 0 < s.r 10) → (¬ (loss s.r 5 0)) → (¬ (loss s.r 16 2)) → (s.r 2 < s.r 16) → False := by
  intro u0 u1 u2 u3
  have u4 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u5 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lt_trans u4 u3))
  have u6 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u5
  have u7 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u0
  have u8 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u0
  have u9 : loss s.r 10 5 := Classical.byContradiction (fun w => derive5 s u1 u6 w u7 u8 u2 u3)
  have u10 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u11 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u10)) u0)
  exact not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 u9 (by decide))) u11

lemma derive37 (s : Trap) :
    (¬ (loss s.r 0 14)) → (s.r 0 < s.r 16) → (¬ (loss s.r 16 1)) → False := by
  intro u0 u1 u2
  have u3 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => derive15 s u1 w u0)
  have u4 : loss s.r 0 17 := Classical.byContradiction (fun w => derive20 s u3 u0 u2 w)
  have u5 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  exact u5 (lookup s.r 0 17 0 1 u4 (by decide))

lemma derive38 (s : Trap) :
    (s.r 0 < s.r 16) → (s.r 2 < s.r 16) → False := by
  intro u0 u1
  have u2 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 0 w (by decide))) u0
  have u3 : loss s.r 0 14 := Classical.byContradiction (fun w => derive37 s w u0 u2)
  have u4 : s.r 0 < s.r 10 := Classical.byContradiction (fun w => w (lookup s.r 0 14 0 10 u3 (by decide)))
  have u5 : ¬ (loss s.r 16 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 2 16 0 w (by decide))) u0
  have u6 : loss s.r 5 0 := Classical.byContradiction (fun w => derive36 s u4 w u5 u1)
  have u7 : ¬ (s.r 0 < s.r 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 0 5 0 u6 (by decide))) w
  have u8 : ¬ (loss s.r 0 5) := fun w => u7 (lookup s.r 0 5 0 5 w (by decide))
  have u9 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u4
  have u10 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u11 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u10)) u4)
  have u12 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u11
  have u13 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u4
  have u14 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u15 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lt_trans u14 u1))
  have u16 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u15
  have u17 : ¬ (loss s.r 16 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 10 16 2 w (by decide))) u1
  have u18 : loss s.r 0 10 := Classical.byContradiction (fun w => reject17 s u8 w u9 u12 u13 u16 u17)
  have u19 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => w (lookup s.r 0 10 0 2 u18 (by decide)))
  have u20 : ¬ (s.r 2 < s.r 5) := fun w => u7 (lt_trans u19 w)
  have u21 : ¬ (loss s.r 2 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 16 2 0 w (by decide))) u19
  exact derive4 s u20 u21 u5 u1

lemma derive39 (s : Trap) :
    (s.r 2 < s.r 16) → False := by
  intro u0
  have u1 : ¬ (s.r 0 < s.r 16) := fun w => derive38 s w u0
  have u2 : ¬ (s.r 0 < s.r 2) := fun w => u1 (lt_trans w u0)
  have u3 : ¬ (loss s.r 0 10) := fun w => u2 (lookup s.r 0 10 0 2 w (by decide))
  have u4 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u5 : s.r 1 < s.r 16 := Classical.byContradiction (fun w => w (lt_trans u4 u0))
  have u6 : ¬ (loss s.r 16 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 1 16 1 w (by decide))) u5
  have u7 : ¬ (loss s.r 1 16) := fun w => u1 (lookup s.r 1 16 0 16 w (by decide))
  have u8 : s.r 0 < s.r 14 := Classical.byContradiction (fun w => derive17 s w u6 u7)
  have u9 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u10 : ¬ (loss s.r 0 17) := fun w => u9 (lookup s.r 0 17 0 1 w (by decide))
  have u11 : loss s.r 0 14 := Classical.byContradiction (fun w => derive20 s u8 w u6 u10)
  have u12 : s.r 0 < s.r 10 := Classical.byContradiction (fun w => w (lookup s.r 0 14 0 10 u11 (by decide)))
  have u13 : ¬ (loss s.r 10 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 0 10 0 w (by decide))) u12
  have u14 : s.r 1 < s.r 10 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u12)
  have u15 : ¬ (loss s.r 10 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 5 10 1 w (by decide))) u14
  have u16 : ¬ (loss s.r 10 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 10 16 10 0 w (by decide))) u12
  have u17 : ¬ (loss s.r 16 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 5 16 1 w (by decide))) u5
  have u18 : ¬ (loss s.r 16 10) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 16 10 16 2 w (by decide))) u0
  have u19 : loss s.r 0 5 := Classical.byContradiction (fun w => reject17 s w u3 u13 u15 u16 u17 u18)
  have u20 : loss s.r 5 0 := Classical.byContradiction (fun w => derive3 s u2 w u13 u15 u16 u17 u18)
  have u21 : ¬ (s.r 0 < s.r 5) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 5 0 5 0 u20 (by decide))) w
  exact u21 (lookup s.r 0 5 0 5 u19 (by decide))

lemma derive40 (s : Trap) :
    (s.r 0 < s.r 20) → (¬ (s.r 0 < s.r 16)) → False := by
  intro u0 u1
  have u2 : s.r 1 < s.r 2 := Classical.byContradiction (fun w => derive27 s w)
  have u3 : ¬ (loss s.r 2 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 9 2 1 w (by decide))) u2
  have u4 : ¬ (s.r 2 < s.r 16) := fun w => derive39 s w
  have u5 : ¬ (loss s.r 2 20) := fun w => u4 (lookup s.r 2 20 2 16 w (by decide))
  have u6 : ¬ (loss s.r 0 20) := fun w => u1 (lookup s.r 0 20 0 16 w (by decide))
  have u7 : ¬ (loss s.r 20 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 0 20 0 w (by decide))) u0
  have u8 : ¬ (loss s.r 20 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 2 20 0 w (by decide))) u0
  have u9 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u10 : s.r 1 < s.r 20 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u0)
  have u11 : ¬ (loss s.r 20 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 9 20 1 w (by decide))) u10
  have u12 : loss s.r 0 9 := Classical.byContradiction (fun w => reject66 s w u6 u3 u5 u7 u8 u11)
  have u13 : s.r 0 < s.r 9 := Classical.byContradiction (fun w => w (lookup s.r 0 9 0 9 u12 (by decide)))
  have u14 : ¬ (loss s.r 9 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 0 9 0 w (by decide))) u13
  have u15 : ¬ (loss s.r 9 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 9 2 9 0 w (by decide))) u13
  have u16 : ¬ (s.r 9 < s.r 16) := fun w => u1 (lt_trans u13 w)
  have u17 : ¬ (loss s.r 9 20) := fun w => u16 (lookup s.r 9 20 9 16 w (by decide))
  exact reject1 s u3 u5 u14 u15 u17 u7 u8 u11

lemma derive41 (s : Trap) :
    (¬ (loss s.r 0 28)) → False := by
  intro u0
  have u1 : ¬ (s.r 0 < s.r 2) := fun w => derive35 s u0 w
  have u2 : ¬ (loss s.r 1 2) := fun w => u1 (lookup s.r 1 2 0 2 w (by decide))
  have u3 : ¬ (loss s.r 2 1) := fun w => derive28 s w
  have u4 : s.r 0 < s.r 28 := Classical.byContradiction (fun w => derive24 s w u2 u3)
  have u5 : ¬ (loss s.r 28 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 0 28 0 w (by decide))) u4
  have u6 : ¬ (loss s.r 28 1) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 28 1 28 0 w (by decide))) u4
  have u7 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u8 : ¬ (loss s.r 0 3) := fun w => u7 (lookup s.r 0 3 0 1 w (by decide))
  exact derive23 s u5 u6 u2 u0 u3 u8
lemma contradiction_for (s : Trap) : False := by
  have u0 : ¬ (s.r 2 < s.r 16) := fun w => derive39 s w
  have u1 : loss s.r 0 28 := Classical.byContradiction (fun w => derive41 s w)
  have u2 : s.r 0 < s.r 20 := Classical.byContradiction (fun w => w (lookup s.r 0 28 0 20 u1 (by decide)))
  have u3 : s.r 0 < s.r 16 := Classical.byContradiction (fun w => derive40 s u2 w)
  have u4 : s.r 0 < s.r 2 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u3)
  have u5 : ¬ (loss s.r 2 16) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 2 16 2 0 w (by decide))) u4
  have u6 : ¬ (loss s.r 20 0) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 0 20 0 w (by decide))) u2
  have u7 : ¬ (loss s.r 20 2) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 2 20 0 w (by decide))) u2
  have u8 : ¬ (s.r 0 < s.r 1) := fun w => derive34 s w
  have u9 : s.r 1 < s.r 20 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u8)) u2)
  have u10 : ¬ (loss s.r 20 9) := fun w => not_lt_of_ge (le_of_lt (lookup s.r 20 9 20 1 w (by decide))) u9
  exact derive31 s u0 u3 u5 u6 u7 u10
end EfSurrogate

open EfSurrogate

theorem ef1_four_no_surrogate :
    ∃ v : Profile, ∀ w : Bag → ℝ, ∃ A : Slot → Bag, (∀ g, ∃! s, g ∈ A s) ∧
      seats (fun _ => w) A ∧ ¬ seats v A := by
  refine ⟨rows,?_⟩
  intro w
  by_contra no
  refine contradiction_for ⟨w ∘ bag,?_⟩
  intro t a b c ab ac bc ha hb hc
  apply no
  refine ⟨board t,cover t,?_,no_seats t⟩
  let f : Agent → Slot := ![a,b,c]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind
  have ht (i : Agent) : rest (w ∘ bag) t (f i) := by
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  refine ⟨f,inj,fun i j => ?_⟩
  exact success w _ _ (bound _ _) (bound _ _) (ht i j)

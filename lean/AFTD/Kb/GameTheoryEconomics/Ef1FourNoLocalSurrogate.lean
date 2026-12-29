import AFTD.Prelude

/-!
# ef1_four_no_local_surrogate

Topic: fair_division   Node: 4ec8a355ebbe

Provenance: original. Related work: Original. Related work: OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

On eight items indexed by Fin 8, there exist a profile v of four real set valuations and a family A indexed by Fin 3 of boards with four slots each. For all i,j distinct from 3, v i and v j agree at each bundle X other than {0} and {0,1}. The fourth valuation is 1 when X is a subset of {0,1} and 0 otherwise. A board is a full partition if every item belongs to exactly one slot. Empty slots and repeated empty bundles are allowed. A board admits an EF1 assignment when the four agents can be injected into its four slots and each agent can compare their assigned bundle with every slot either directly or after removing one item total from either bundle. There is some full partition B of the eight items admitting an EF1 assignment for v. Each of the three boards A t is itself a full partition of the eight items, and none admits an EF1 assignment for v. For every real set function w satisfying w(X) ≤ w(Y) whenever X and Y both omit 0 and v 0 X < v 0 Y, at least one board A t admits an EF1 assignment for the profile w,w,w,v 3.
-/

namespace EfNested
open Finset

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

abbrev Item := Fin 8
abbrev Bag := Finset Item
abbrev Slot := Fin 4
abbrev Profile := Slot → Bag → ℝ
abbrev Board := Slot → Bag

def seats (v : Profile) (A : Board) : Prop :=
  ∃ f : Slot → Slot, Function.Injective f ∧ ∀ i j,
    v i (A j) ≤ v i (A (f i)) ∨
    ∃ g ∈ A (f i) ∪ A j, v i ((A j).erase g) ≤ v i ((A (f i)).erase g)

/- The items in order are g, x, a, b, c, d, e, f. -/
private def board : Fin 3 → Board :=
  ![![{0,1}, {2,5}, {3,6}, {4,7}],
    ![{0}, {1,2,5}, {3,7}, {4,6}],
    ![{0,1}, {2,3,4}, {5,6}, {7}]]

private def other : Board := ![{0,2}, {1,3}, {4,5}, {6,7}]

private def score (i : Slot) (X : Bag) : ℕ :=
  if i = 3 then (if X ⊆ ({0,1} : Bag) then 1 else 0)
  else if X = {0,1} then (if i = 0 then 4 else 0)
  else if X = {0} then ![4,10,0,0] i
  else if X = ∅ then 10
  else if X = {1} then 4
  else if X = {5} ∨ X = {6} then 2
  else if X = {2,5} ∨ X = {3,6} ∨ X = {4,7} then 3
  else if X = {1,2,5} ∨ X = {3,7} ∨ X = {4,6} then 9
  else if X = {2,3,4} ∨ X = {2,3} ∨ X = {2,4} ∨ X = {3,4} then 8
  else if X = {5,6} then 16
  else 0

private def value (i : Slot) (X : Bag) : ℝ := score i X

private lemma cast_lt {i : Slot} {X Y : Bag} (h : score i X < score i Y) :
    value i X < value i Y := by
  unfold value
  exact Nat.cast_lt.mpr h

private lemma cover (A : Board)
    (h : ∀ x : Item, ∃ i : Slot, ∀ s, x ∈ A s ↔ s = i) :
    ∀ x, ∃! s, x ∈ A s := by
  intro x
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, (hi i).mpr rfl, fun s hs => (hi s).mp hs⟩

private lemma other_seats : seats value other := by
  have zero : ∀ i j : Slot, score i (other j) = 0 := by decide +kernel
  refine ⟨id, Function.injective_id, fun i j => Or.inl ?_⟩
  simp only [value, id_eq, zero, le_refl]

/- On the first two partitions, the binary voter and one other voter both
   require slot zero. On the third, three voters can only use slots 1 and 2. -/
private def allowed (t : Fin 3) (i s : Slot) : Bool :=
  if t = 2 then decide (i = 3 ∨ s = 1 ∨ s = 2)
  else decide ((i ≠ 3 ∧ i.val ≠ t.val) ∨ s = 0)

private def loses (i : Slot) (X Y : Bag) : Bool :=
  decide (score i X < score i Y ∧
    ∀ g : Item, score i (X.erase g) < score i (Y.erase g))

private lemma rejection : ∀ t : Fin 3, ∀ i s : Slot, allowed t i s = false →
    ∃ j : Slot, loses i (board t s) (board t j) = true := by
  decide +kernel

private lemma blocked (t : Fin 3) : ¬ seats value (board t) := by
  have no : ∀ n : Fin 3, ∀ a b c d : Slot,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      allowed n 0 a = true → allowed n 1 b = true →
      allowed n 2 c = true → allowed n 3 d = true → False := by
    intro n a b c d ab ac ad bc bd cd
    fin_cases n <;> simp [allowed] <;> grind
  rintro ⟨f, hf, ok⟩
  have pass (i : Slot) : allowed t i (f i) = true := by
    cases he : allowed t i (f i) with
    | true => rfl
    | false =>
      obtain ⟨j, hj⟩ := rejection t i (f i) he
      unfold loses at hj
      obtain ⟨hr, hd⟩ := of_decide_eq_true hj
      exfalso
      rcases ok i j with h | ⟨g, _, h⟩
      · exact (not_lt_of_ge h) (cast_lt hr)
      exact (not_lt_of_ge h) (cast_lt (hd g))
  exact no t (f 0) (f 1) (f 2) (f 3)
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (pass 0) (pass 1) (pass 2) (pass 3)

private def respects (w : Bag → ℝ) : Prop :=
  ∀ X Y : Bag, 0 ∉ X → 0 ∉ Y → score 0 X < score 0 Y → w X ≤ w Y

private def replacement (w : Bag → ℝ) (i : Slot) : Bag → ℝ :=
  if i = 3 then value 3 else w

private lemma binary_top (X Y : Bag) (h : score 3 Y = 1) : value 3 X ≤ value 3 Y := by
  unfold value
  apply Nat.cast_le.mpr
  rw [h]
  unfold score
  rw [if_pos rfl]
  split <;> decide

private def rot : Slot → Slot := ![1,2,3,0]

/- In partitions zero and one, the three slots away from g tolerate each
   other by shortening the rival. This works even after breaking ties. -/
private lemma away : ∀ t : Fin 3, t ≠ 2 → ∀ i j : Slot, i ≠ 3 → j ≠ 0 →
    rot i ≠ j → ∃ g ∈ board t (rot i) ∪ board t j,
      0 ∉ (board t j).erase g ∧ 0 ∉ (board t (rot i)).erase g ∧
      score 0 ((board t j).erase g) < score 0 ((board t (rot i)).erase g) := by
  decide +kernel

private lemma first_two (w : Bag → ℝ) (hw : respects w) (t : Fin 3) (ht : t ≠ 2)
    (h : ∀ s : Slot, s ≠ 0 → w (board t 0) ≤ w (board t s)) :
    seats (replacement w) (board t) := by
  have inj : ∀ i j : Slot, rot i = rot j → i = j := by decide
  have nz : ∀ i : Slot, i ≠ 3 → rot i ≠ 0 := by decide
  have high : ∀ n : Fin 3, score 3 (board n 0) = 1 := by decide
  refine ⟨rot, fun {i j} e => inj i j e, ?_⟩
  intro i j
  by_cases hi : i = 3
  · subst i
    exact Or.inl (binary_top _ (board t 0) (high t))
  simp only [replacement, if_neg hi]
  by_cases hj : j = 0
  · subst j
    exact Or.inl (h _ (nz i hi))
  by_cases eq : rot i = j
  · subst j
    exact Or.inl le_rfl
  obtain ⟨g, hg, hx, hy, he⟩ := away t ht i j hi hj eq
  exact Or.inr ⟨g, hg, hw _ _ hx hy he⟩

/- Failure on each of the first two partitions forces one lower bound.
   In the third partition a comparison can use either of them. -/
private def enough (X Y : Bag) : Bool :=
  decide (0 ∉ Y ∧
    ((X = {0,1} ∧ score 0 Y < 3) ∨ (X = {0} ∧ score 0 Y < 9) ∨
      (0 ∉ X ∧ score 0 Y < score 0 X)))

private lemma third_check : ∀ i j : Slot, i ≠ 3 → i ≠ j →
    enough (board 2 i) (board 2 j) = true ∨
    ∃ g ∈ board 2 i ∪ board 2 j,
      enough ((board 2 i).erase g) ((board 2 j).erase g) = true := by
  decide +kernel

private lemma third (w : Bag → ℝ) (hw : respects w)
    (hu : ∀ Y : Bag, 0 ∉ Y → score 0 Y < 3 → w Y ≤ w {0,1})
    (hv : ∀ Y : Bag, 0 ∉ Y → score 0 Y < 9 → w Y ≤ w {0}) :
    seats (replacement w) (board 2) := by
  have lift (X Y : Bag) (e : enough X Y = true) : w Y ≤ w X := by
    unfold enough at e
    obtain ⟨hy, h⟩ := of_decide_eq_true e
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx, h⟩
    · exact hu _ hy h
    · exact hv _ hy h
    exact hw _ _ hy hx h
  refine ⟨id, Function.injective_id, ?_⟩
  intro i j
  by_cases hi : i = 3
  · subst i
    refine Or.inr ⟨7, mem_union.mpr (Or.inl (by decide)), ?_⟩
    exact binary_top _ ((board 2 3).erase 7) (by decide)
  simp only [replacement, if_neg hi, id_eq]
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  rcases third_check i j hi hij with h | ⟨g, hg, h⟩
  · exact Or.inl (lift _ _ h)
  exact Or.inr ⟨g, hg, lift _ _ h⟩

private lemma some_partition (w : Bag → ℝ) (hw : respects w) :
    ∃ t, seats (replacement w) (board t) := by
  by_cases hu : ∀ s : Slot, s ≠ 0 → w (board 0 0) ≤ w (board 0 s)
  · exact ⟨0, first_two w hw 0 (by decide) hu⟩
  by_cases hv : ∀ s : Slot, s ≠ 0 → w (board 1 0) ≤ w (board 1 s)
  · exact ⟨1, first_two w hw 1 (by decide) hv⟩
  push Not at hu hv
  obtain ⟨a, ha, ua⟩ := hu
  obtain ⟨b, hb, vb⟩ := hv
  have p : ∀ s : Slot, s ≠ 0 → 0 ∉ board 0 s ∧ score 0 (board 0 s) = 3 := by decide
  have q : ∀ s : Slot, s ≠ 0 → 0 ∉ board 1 s ∧ score 0 (board 1 s) = 9 := by decide
  refine ⟨2, third w hw ?_ ?_⟩
  · intro Y hy h
    exact (hw Y _ hy (p a ha).1 (by rw [(p a ha).2]; exact h)).trans ua.le
  intro Y hy h
  exact (hw Y _ hy (q b hb).1 (by rw [(q b hb).2]; exact h)).trans vb.le

end EfNested

open EfNested in
/-- Three partitions rule out fixed-partition transfer even with only two exceptional bundles. -/
theorem ef1_four_no_local_surrogate :
    ∃ (v : Profile) (A : Fin 3 → Board),
      (∀ i j : Slot, i ≠ 3 → j ≠ 3 → ∀ X : Bag,
        X ≠ {0} → X ≠ {0,1} → v i X = v j X) ∧
      (∀ X, v 3 X = if X ⊆ ({0,1} : Bag) then 1 else 0) ∧
      (∃ B : Board, (∀ g, ∃! s, g ∈ B s) ∧ seats v B) ∧
      (∀ t, (∀ g, ∃! s, g ∈ A t s) ∧ ¬ seats v (A t)) ∧
      ∀ w : Bag → ℝ, (∀ X Y, 0 ∉ X → 0 ∉ Y → v 0 X < v 0 Y → w X ≤ w Y) →
        ∃ t, seats (fun i => if i = 3 then v 3 else w) (A t) := by
  refine ⟨value, board, ?_, ?_, ⟨other, cover other (by decide +kernel), other_seats⟩, ?_, ?_⟩
  · intro i j hi hj X h₀ h₁
    simp only [value, score, if_neg hi, if_neg hj, if_neg h₀, if_neg h₁]
  · intro X
    unfold value score
    rw [if_pos rfl]
    split <;> simp
  · have partition : ∀ t : Fin 3, ∀ x : Item,
        ∃ i : Slot, ∀ s, x ∈ board t s ↔ s = i := by decide +kernel
    exact fun t => ⟨cover _ (partition t), blocked t⟩
  intro w hw
  exact some_partition w (fun X Y hx hy h => hw X Y hx hy (cast_lt h))

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_no_pair_with_spare

Topic: fair_division   Node: a5015fa53a6d

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. The five-item obstruction in ef1_four_no_surrogate concerns changing all three valuations to a single common one and preserves partitions alone. This four-item obstruction allows two auxiliary orders and requires the same spare. Experiments 87171, 87180, 87184 and 87187.

There exist three real-valued set functions on subsets of four items, forming a profile v, such that for every two real-valued set functions u and w on those same items there is a partition A into four indexed slots, possibly empty, on which observers u, u, w in that order can be seated with slot 0 spare but v cannot be seated with slot 0 spare. Each item is in exactly one slot. A seating assigns observers to distinct slots other than 0, with each observer valuing its own bundle at least as highly as every other bundle, including the spare, either directly or after deleting a single item in their union from both bundles. The deletion is chosen separately per observer and rival.
-/

namespace EfPairSurrogate
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Bag := Finset (Fin 4)
abbrev Slot := Fin 4
abbrev Agent := Fin 3
abbrev Profile := Agent → Bag → ℝ

/-- Slot zero is reserved. The observers take distinct remaining slots
and compare with all four slots, including the reserved one. -/
def seats (v : Profile) (A : Slot → Bag) : Prop :=
  ∃ f : Agent → Slot, Function.Injective f ∧ (∀ i, f i ≠ 0) ∧
    ∀ i j, EfVacant.Test (v i) (A (f i)) (A j)

def bag (x : ℕ) : Bag := univ.filter fun i => x.testBit i.val
def code (X : Bag) : ℕ :=
  (if 0 ∈ X then 1 else 0) + (if 1 ∈ X then 2 else 0) + (if 2 ∈ X then 4 else 0) +
  (if 3 ∈ X then 8 else 0)
def del (x : ℕ) (i : Fin 4) := if x.testBit i.val then x - 2^i.val else x

lemma read (x : ℕ) (h : x < 16) : code (bag x) = x := by
  have check : ∀ i : Fin 16, code (bag i.val) = i.val := by decide +kernel
  exact check ⟨x,h⟩
lemma deleted (x : ℕ) (h : x < 16) (i : Fin 4) : bag (del x i) = (bag x).erase i := by
  have check : ∀ t : Fin 16, ∀ j k : Fin 4,
      (del t.val j).testBit k.val = true ↔ k ≠ j ∧ t.val.testBit k.val = true := by
    decide +kernel
  ext k
  simpa [bag] using check ⟨x,h⟩ i k
lemma small (x : ℕ) (h : x < 16) (i : Fin 4) : del x i < 16 := by
  unfold del
  split
  · exact lt_of_le_of_lt (Nat.sub_le _ _) h
  exact h

def boards : Fin 8 → Slot → ℕ :=
  ![![4,1,10,0], ![6,9,0,0], ![8,1,2,4], ![8,3,4,0],
    ![9,6,0,0], ![11,4,0,0], ![12,1,2,0], ![14,1,0,0]]

def board (t : Fin 8) (s : Slot) : Bag := bag (boards t s)
lemma bound : ∀ t i, boards t i < 16 := by decide +kernel
lemma cover (t : Fin 8) : ∀ g, ∃! s, g ∈ board t s := by
  have test : ∀ n : Fin 8, ∀ i : Fin 4, ∃ j : Slot, ∀ k, (boards n k).testBit i.val = true ↔ k = j := by
    decide +kernel
  intro g
  obtain ⟨s,hs⟩ := test t g
  simp only [board,bag,mem_filter,mem_univ,true_and,hs]
  exact ⟨s,rfl,fun _ h => h⟩

def tab (i : Agent) (x : ℕ) : ℕ :=
  (![[1,0,2,15,3,14,12,13,11,8,7,9,5,4,6,10],
     [4,3,2,1,0,5,6,10,7,14,8,13,11,9,12,15],
     [4,5,6,3,1,2,0,10,7,13,8,9,12,11,14,15]] i : List ℕ).getD x 0

def rows (i : Agent) (X : Bag) : ℝ := tab i (code X)

def check (i : Agent) (x y : ℕ) : Bool :=
  decide (tab i y ≤ tab i x ∨ ∃ j : Fin 4, tab i (del y j) ≤ tab i (del x j))
def accepts (t : Fin 8) (i : Agent) (s : Slot) : Bool :=
  decide (∀ j, check i (boards t s) (boards t j) = true)

lemma cast_check (i : Agent) (x y : ℕ) (hx : x < 16) (hy : y < 16)
    (ok : EfVacant.Test (rows i) (bag x) (bag y)) :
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
  have no : ∀ n : Fin 8, ∀ a b c : Slot, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a ≠ b → a ≠ c → b ≠ c →
      accepts n 0 a → accepts n 1 b → accepts n 2 c → False := by decide +kernel
  rintro ⟨f,hf,free,ok⟩
  have win (i : Agent) : accepts t i (f i) := by
    unfold accepts
    apply decide_eq_true
    exact fun j => cast_check i _ _ (bound t (f i)) (bound t j) (ok i j)
  exact no t _ _ _ (free 0) (free 1) (free 2)
      (hf.ne (by decide : (0 : Agent) ≠ 1)) (hf.ne (by decide : (0 : Agent) ≠ 2))
      (hf.ne (by decide : (1 : Agent) ≠ 2)) (win 0) (win 1) (win 2)

def loss (r : ℕ → ℝ) (x y : ℕ) : Prop :=
  r x < r y ∧ ∀ i : Fin 4, r (del x i) < r (del y i)
def rest (r : ℕ → ℝ) (t : Fin 8) (s : Slot) := ∀ j, ¬ loss r (boards t s) (boards t j)

lemma success (w : Bag → ℝ) (x y : ℕ) (hx : x < 16) (hy : y < 16)
    (e : ¬ loss (w ∘ bag) x y) : EfVacant.Test w (bag x) (bag y) := by
  unfold EfVacant.Test
  by_contra! no
  apply e
  refine ⟨no.1, fun i => ?_⟩
  simp only [Function.comp_apply, deleted x hx, deleted y hy]
  by_cases h : i ∈ bag x ∪ bag y
  · exact no.2 i h
  simp only [mem_union, not_or] at h
  rw [erase_eq_of_notMem h.1, erase_eq_of_notMem h.2]
  exact no.1

lemma seat_pair (u w : Bag → ℝ) (t : Fin 8) (a b c : Slot)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : rest (u ∘ bag) t a) (hb : rest (u ∘ bag) t b) (hc : rest (w ∘ bag) t c) :
    seats (fun i => if i = 2 then w else u) (board t) := by
  let f : Agent → Slot := ![a,b,c]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind
  refine ⟨f,inj,?_,?_⟩
  · intro i
    fin_cases i
    · exact a0
    · exact b0
    exact c0
  intro i j
  fin_cases i
  · exact success u _ _ (bound t a) (bound t j) (ha j)
  · exact success u _ _ (bound t b) (bound t j) (hb j)
  exact success w _ _ (bound t c) (bound t j) (hc j)

structure Trap where
  u : ℕ → ℝ
  w : ℕ → ℝ
  stop : ∀ t : Fin 8, ∀ i j k : Slot, i ≠ 0 → j ≠ 0 → k ≠ 0 →
    i ≠ j → i ≠ k → j ≠ k → rest u t i → rest u t j → rest w t k → False

def shrink (x k : ℕ) : ℕ := if hk : k < 4 then del x ⟨k,hk⟩ else x

lemma shrinks (v : ℕ → ℝ) (x y k : ℕ) (h : loss v x y) :
    v (shrink x k) < v (shrink y k) := by
  by_cases hk : k < 4
  · simpa only [shrink, dif_pos hk] using h.2 ⟨k,hk⟩
  simpa only [shrink, dif_neg hk] using h.1

lemma cutPos (v : ℕ → ℝ) (x y k : ℕ) :
    loss v x y → ¬ v (shrink x k) < v (shrink y k) → False :=
  fun h n => n (shrinks v x y k h)

lemma cutNeg (v : ℕ → ℝ) (x y k : ℕ) :
    loss v x y → v (shrink y k) < v (shrink x k) → False :=
  fun h n => lt_asymm (shrinks v x y k h) n

lemma cutSame (v : ℕ → ℝ) (x y k : ℕ) (e : shrink x k = shrink y k) :
    loss v x y → False := by
  intro l
  have h := shrinks v x y k l
  rw [e] at h
  exact lt_irrefl _ h

lemma pos (v : ℕ → ℝ) (x y z : ℕ) :
    v x < v y → v y < v z → ¬ v x < v z → False :=
  fun a b c => c (lt_trans a b)
lemma neg (v : ℕ → ℝ) (x y z : ℕ) :
    ¬ v x < v y → ¬ v y < v z → v x < v z → False :=
  fun a b c => (not_lt.mpr (le_trans (le_of_not_gt b) (le_of_not_gt a))) c

lemma clash (s : Trap) (t : Fin 8) (i j k : Slot)
    (h : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    ¬ loss s.u (boards t i) (boards t 0) →
    ¬ loss s.u (boards t i) (boards t 1) →
    ¬ loss s.u (boards t i) (boards t 2) →
    ¬ loss s.u (boards t i) (boards t 3) →
    ¬ loss s.u (boards t j) (boards t 0) →
    ¬ loss s.u (boards t j) (boards t 1) →
    ¬ loss s.u (boards t j) (boards t 2) →
    ¬ loss s.u (boards t j) (boards t 3) →
    ¬ loss s.w (boards t k) (boards t 0) →
    ¬ loss s.w (boards t k) (boards t 1) →
    ¬ loss s.w (boards t k) (boards t 2) →
    ¬ loss s.w (boards t k) (boards t 3) → False := by
  intro a b c d e f g l m n o p
  obtain ⟨a0,b0,c0,hij,hik,hjk⟩ := h
  apply s.stop t i j k a0 b0 c0 hij hik hjk
  · intro r
    fin_cases r
    · exact a
    · exact b
    · exact c
    · exact d
  · intro r
    fin_cases r
    · exact e
    · exact f
    · exact g
    · exact l
  intro r
  fin_cases r
  · exact m
  · exact n
  · exact o
  · exact p

open Lean Elab Term Mathlib.Tactic.Sat in
elab "surrogateRup " cnf:str ppSpace lrat:str ppSpace "[" hs:term,* "]" : term => do
  let txt := cnf.getString
  let cert := lrat.getString
  let .success _ (_, arr) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,txt.startPos⟩
    | throwError "invalid CNF"
  let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_,cert.startPos⟩
    | throwError "invalid LRAT"
  let ts := hs.getElems
  unless arr.size == ts.size do throwError "missing hypotheses"
  let mut atoms : Std.HashMap Nat Expr := {}
  let mut clauses : Array (Array Int) := #[#[]]
  let mut bindings : Array (Expr × Expr) := #[]
  for i in [:arr.size] do
    let e ← elabTermAndSynthesize ts[i]! none
    let ty ← instantiateMVars (← Meta.inferType e)
    let mut rest := ty
    for l in arr[i]! do
      let .forallE _ t b _ := rest | throwError "expected implication at input {i}"
      if l > 0 && !t.isAppOfArity ``Not 1 then throwError "expected negation at {i}"
      atoms := atoms.insert l.natAbs (if l > 0 then t.appArg! else t)
      rest := b
    unless rest.isConstOf ``False do throwError "expected conflict at {i}"
    bindings := bindings.push (ty,e)
    clauses := clauses.push arr[i]!
  let atom := fun (_d : Nat) (l : Int) => atoms[l.natAbs]!
  let no := fun (d : Nat) (l : Int) =>
    if l > 0 then mkApp (Lean.mkConst ``Not) (atom d l) else atom d l
  let typ := fun (d : Nat) (ls : Array Int) =>
    (ls.mapIdx fun j l => no (d+j) l).foldr (mkForall `h default) (Lean.mkConst ``False)
  let nest := fun (bindings : Array (Expr × Expr)) (body : Expr) =>
    bindings.foldr (fun b e => Expr.letE `h b.1 b.2 e true) body
  for step in steps do
    let .add cid ls refs := step | continue
    unless cid == clauses.size do throwError "require contiguous addition indices"
    let n := bindings.size
    let mut active : Std.HashMap Int Nat := {}
    for i in [:ls.size] do
      active := active.insert ls[i]! (n + i + 1)
    let mut line : Array (Expr × Expr) := #[]
    let mut contradiction := none
    for ref in refs do
      let id := ref.toNat
      unless id > 0 && id < clauses.size do throwError "invalid RUP reference"
      let clause := clauses[id]!
      let d := n + ls.size + line.size
      let mut missing := (0 : Int)
      for l in clause do
        unless active.contains l do
          unless missing == 0 do throwError "nonunit RUP reference"
          missing := l
      let under := if missing == 0 then d else d+1
      let mut e := mkBVar (under-id)
      for l in clause do
        e := mkApp e (mkBVar (if l == missing then 0 else under-active[l]!))
      if missing == 0 then
        contradiction := some e
        break
      -- All other literals are already false. The unit must be true.
      e := mkLambda `u default (no d missing) e
      if missing > 0 then
        e := mkApp2 (Lean.mkConst ``Classical.byContradiction) (atom d missing) e
      line := line.push (no d (-missing), e)
      active := active.insert (-missing) (d+1)
    let some clash := contradiction | throwError "RUP without conflict"
    let pf := (ls.mapIdx fun j l => no (n+j) l).foldr (mkLambda `h default) (nest line clash)
    bindings := bindings.push (typ n ls, pf)
    clauses := clauses.push ls
  unless clauses.back!.isEmpty do throwError "expected final empty clause"
  Meta.mkAuxTheorem (Lean.mkConst ``False) (nest bindings (mkBVar 0))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma contradiction_for (s : Trap) : False := by
  exact surrogateRup "p cnf 151 140\n-1 2 0\n-1 -3 0\n-5 0\n-6 9 0\n-11 0\n-12 -7 0\n-16 -7 0\n-17 0\n-18 -7 0\n-21 0\n-22 0\n-23 25 0\n-23 26 0\n-27 0\n1 5 6 11 12 16 17 18 21 22 23 27 0\n-28 0\n-29 0\n-30 20 0\n-31 0\n-32 -26 0\n-36 -26 0\n-40 0\n-41 -26 0\n1 5 6 11 28 29 30 31 32 36 40 41 0\n-46 0\n-48 0\n-49 -51 0\n-55 0\n-56 -19 0\n-56 -57 0\n-58 2 0\n-60 3 0\n-61 25 0\n-63 24 0\n49 55 56 58 60 31 61 63 27 0\n-65 -66 0\n-65 -67 0\n-71 0\n-72 -24 0\n-72 -44 0\n-72 -64 0\n58 60 31 65 71 72 0\n-73 19 0\n-73 -3 0\n-74 20 0\n-74 -3 0\n-75 19 0\n-75 -20 0\n-77 -20 0\n-77 3 0\n-78 0\n-79 2 0\n-79 -20 0\n-80 24 0\n-80 -43 0\n-81 -43 0\n-81 44 0\n-82 -43 0\n-82 25 0\n-83 0\n73 5 74 1 75 77 78 79 80 81 82 83 0\n-84 -2 0\n-85 -2 0\n-86 -2 0\n-87 0\n-88 -25 0\n-90 -25 0\n-91 0\n-92 -25 0\n73 5 74 1 84 85 86 87 88 90 91 92 0\n-94 25 0\n-95 76 0\n-95 -96 0\n-98 0\n-99 -96 0\n-99 100 0\n-101 -20 0\n-101 -96 0\n-102 -14 0\n-102 -4 0\n-103 0\n-104 0\n-105 25 0\n-105 106 0\n95 98 99 101 84 102 87 103 104 105 21 27 0\n-107 0\n-108 3 0\n-108 96 0\n-109 -45 0\n-111 0\n95 98 99 101 107 108 28 31 80 109 83 111 0\n-112 -106 0\n-114 0\n-115 -106 0\n-116 -106 0\n84 102 87 103 107 108 28 31 112 114 115 116 0\n-120 66 0\n-120 68 0\n-121 0\n-122 -25 0\n-122 -62 0\n60 58 31 120 121 122 0\n-123 51 0\n-123 -100 0\n-126 57 0\n-126 96 0\n-127 64 0\n-127 106 0\n123 87 103 126 28 31 127 21 27 0\n-129 67 0\n126 28 31 129 83 111 0\n-131 4 0\n-134 14 0\n-136 0\n-137 43 0\n-139 0\n131 5 74 11 134 77 78 136 137 22 139 27 0\n-140 2 0\n-141 0\n-142 34 0\n-144 0\n131 5 74 11 140 29 141 31 142 90 91 144 0\n-145 45 0\n134 77 78 136 140 29 141 31 145 46 94 48 0\n-147 10 0\n-150 7 0\n-151 26 0\n147 5 11 150 29 31 151 22 27 0\n-3 -9 20 0\n-3 -4 2 0\n3 4 -2 0\n-3 -10 7 0\n-20 -14 2 0\n20 14 -2 0\n-20 -76 19 0\n96 100 -2 0\n2 51 -57 0\n-25 -34 43 0\n-25 -68 64 0\n62 66 -24 0\n" "141 -2 95 99 101 3 0 10 14 16 19 65 74 81 82 86 93 87 131 62 80 85 84 92 94 95 96 0\n142 -99 127 0 10 14 16 19 65 81 75 76 106 104 109 0\n143 -2 101 3 127 0 10 14 16 19 65 81 142 141 73 106 136 109 104 0\n144 -2 101 3 0 16 19 65 81 86 93 62 143 87 131 108 80 92 94 95 96 0\n145 102 -2 3 0 10 14 16 19 65 81 86 93 87 62 144 78 106 136 104 109 108 92 94 95 96 0\n146 84 85 1 -25 86 73 74 0 3 65 68 66 67 69 70 0\n147 -96 102 105 84 0 10 14 65 74 81 82 73 75 78 85 0\n148 102 -2 0 10 14 16 19 65 81 86 93 62 63 64 145 2 44 46 146 83 147 88 106 136 104 109 108 92 94 95 96 0\n149 -24 60 58 0 19 38 99 39 42 36 97 140 102 101 0\n150 -2 0 3 5 11 14 51 60 114 116 62 63 64 148 79 80 113 134 112 131 48 49 53 2 44 46 117 146 115 59 55 56 61 0\n151 -26 6 30 0 3 5 16 17 19 22 150 20 21 23 1 24 0\n152 7 151 -3 0 3 5 11 14 17 19 126 132 128 125 0\n153 20 -3 23 0 3 5 8 10 11 14 18 129 2 4 151 127 152 6 7 9 15 0\n154 -3 25 0 3 5 11 14 51 60 114 116 150 12 59 2 44 46 130 52 153 112 48 49 133 113 117 115 55 56 61 0\n155 74 -20 80 73 81 82 0 3 51 60 150 48 49 53 61 1 0\n156 -3 0 3 5 17 19 68 119 121 150 44 46 130 154 118 112 67 122 120 138 55 56 58 155 18 129 153 4 13 151 0\n157 -25 0 19 38 99 150 156 100 31 32 102 97 98 36 139 42 41 0\n158 51 0 10 14 16 19 38 60 65 81 90 150 156 103 137 31 32 105 111 109 110 107 37 41 42 0\n159 0 3 14 16 17 19 25 26 28 38 51 60 74 86 90 114 119 150 156 157 158 1 31 52 118 32 50 87 33 59 71 27 149 34 54 35 29 30 43 47 105 111 110 37 42 40 41 57 107 61 142 45 77 133 135 113 72 124 91 123 89 0\n" [
    cutPos s.u 1 4 0,
    cutNeg s.u 1 4 2,
    cutSame s.u 1 1 0 rfl,
    cutPos s.u 1 10 3,
    cutSame s.u 1 0 0 rfl,
    cutNeg s.u 10 4 2,
    cutNeg s.u 10 1 0,
    cutSame s.u 10 10 1 rfl,
    cutNeg s.u 10 0 4,
    cutSame s.w 0 4 2 rfl,
    cutSame s.w 0 1 0 rfl,
    cutPos s.w 0 10 3,
    cutPos s.w 0 10 4,
    cutSame s.w 0 0 4 rfl,
    clash s 0 1 2 3 (by decide),
    cutSame s.u 0 4 2 rfl,
    cutSame s.u 0 1 0 rfl,
    cutPos s.u 0 10 3,
    cutSame s.u 0 0 4 rfl,
    cutNeg s.w 10 4 2,
    cutNeg s.w 10 1 0,
    cutSame s.w 10 10 1 rfl,
    cutNeg s.w 10 0 4,
    clash s 0 1 3 2 (by decide),
    cutSame s.w 1 1 0 rfl,
    cutSame s.w 1 0 0 rfl,
    cutNeg s.u 9 6 1,
    cutSame s.u 9 9 0 rfl,
    cutNeg s.u 9 0 0,
    cutNeg s.u 9 0 4,
    cutPos s.u 0 6 1,
    cutPos s.u 0 9 3,
    cutPos s.w 0 6 2,
    cutPos s.w 0 9 0,
    (fun p0 p1 p2 p3 p4 p5 p6 p7 p8 => clash s 1 1 2 3 (by decide) p0 p1 p2 p2 p3 p4 p5 p5 p6 p7 p8 p8),
    cutNeg s.w 9 6 0,
    cutNeg s.w 9 6 1,
    cutSame s.w 9 9 0 rfl,
    cutNeg s.w 9 0 0,
    cutNeg s.w 9 0 3,
    cutNeg s.w 9 0 4,
    (fun p0 p1 p2 p3 p4 p5 => clash s 1 2 3 1 (by decide) p0 p1 p2 p2 p0 p1 p2 p2 p3 p4 p5 p5),
    cutPos s.u 1 8 0,
    cutNeg s.u 1 8 3,
    cutPos s.u 1 2 0,
    cutNeg s.u 1 2 1,
    cutPos s.u 2 8 1,
    cutNeg s.u 2 8 3,
    cutNeg s.u 2 1 0,
    cutPos s.u 2 1 1,
    cutSame s.u 2 2 1 rfl,
    cutPos s.u 2 4 1,
    cutNeg s.u 2 4 2,
    cutPos s.w 4 8 2,
    cutNeg s.w 4 8 3,
    cutNeg s.w 4 1 0,
    cutPos s.w 4 1 2,
    cutNeg s.w 4 2 1,
    cutPos s.w 4 2 2,
    cutSame s.w 4 4 2 rfl,
    clash s 2 1 2 3 (by decide),
    cutNeg s.u 4 8 3,
    cutNeg s.u 4 1 0,
    cutNeg s.u 4 2 1,
    cutSame s.u 4 4 2 rfl,
    cutNeg s.w 2 8 3,
    cutNeg s.w 2 1 0,
    cutSame s.w 2 2 1 rfl,
    cutNeg s.w 2 4 2,
    clash s 2 1 3 2 (by decide),
    cutPos s.w 1 2 0,
    cutPos s.u 3 8 0,
    cutNeg s.u 3 8 3,
    cutSame s.u 3 3 0 rfl,
    cutNeg s.u 3 4 2,
    cutPos s.u 3 4 4,
    cutNeg s.u 3 0 0,
    cutNeg s.u 3 0 4,
    cutNeg s.u 4 3 0,
    cutNeg s.u 4 3 1,
    cutSame s.u 4 0 2 rfl,
    cutSame s.w 0 8 3 rfl,
    cutPos s.w 0 3 0,
    cutPos s.w 0 3 4,
    clash s 3 1 2 3 (by decide),
    cutSame s.u 0 8 3 rfl,
    cutPos s.u 0 3 1,
    cutPos s.u 0 3 4,
    cutNeg s.w 4 3 1,
    cutSame s.w 4 0 2 rfl,
    clash s 3 1 3 2 (by decide),
    cutNeg s.w 3 8 3,
    cutSame s.w 3 3 0 rfl,
    cutNeg s.w 3 4 2,
    cutNeg s.w 3 0 4,
    clash s 3 2 3 1 (by decide),
    cutPos s.w 6 9 0,
    cutPos s.w 6 9 2,
    cutSame s.w 6 6 1 rfl,
    cutNeg s.w 6 0 2,
    cutNeg s.w 6 0 4,
    (fun p0 p1 p2 p3 p4 p5 => clash s 4 2 3 1 (by decide) p0 p1 p2 p2 p0 p1 p2 p2 p3 p4 p5 p5),
    cutPos s.u 4 11 1,
    cutNeg s.u 4 11 3,
    cutPos s.u 0 11 1,
    cutPos s.u 0 11 3,
    cutPos s.w 0 11 1,
    cutPos s.w 0 11 3,
    (fun p0 p1 p2 p3 p4 p5 p6 p7 p8 => clash s 5 1 2 3 (by decide) p0 p1 p2 p2 p3 p4 p5 p5 p6 p7 p8 p8),
    cutPos s.w 4 11 1,
    (fun p0 p1 p2 p3 p4 p5 => clash s 5 2 3 1 (by decide) p0 p1 p2 p2 p0 p1 p2 p2 p3 p4 p5 p5),
    cutPos s.u 1 12 3,
    cutPos s.u 2 12 3,
    cutSame s.u 2 0 1 rfl,
    cutPos s.w 0 12 3,
    cutSame s.w 0 2 1 rfl,
    clash s 6 1 2 3 (by decide),
    cutPos s.u 0 12 3,
    cutSame s.u 0 2 1 rfl,
    cutPos s.w 2 12 3,
    cutSame s.w 2 0 1 rfl,
    clash s 6 1 3 2 (by decide),
    cutPos s.w 1 12 3,
    clash s 6 2 3 1 (by decide),
    cutPos s.u 1 14 2,
    cutPos s.u 0 14 2,
    cutPos s.w 0 14 2,
    (fun p0 p1 p2 p3 p4 p5 p6 p7 p8 => clash s 7 1 2 3 (by decide) p0 p1 p2 p2 p3 p4 p5 p5 p6 p7 p8 p8),
    pos s.u 0 1 2,
    pos s.u 0 1 4,
    neg s.u 0 1 4,
    pos s.u 0 1 10,
    pos s.u 0 2 4,
    neg s.u 0 2 4,
    pos s.u 0 2 8,
    neg s.u 0 3 4,
    neg s.u 0 4 9,
    pos s.w 0 2 4,
    pos s.w 0 2 9,
    neg s.w 0 6 8]

end EfPairSurrogate

open EfPairSurrogate in
theorem ef1_four_no_pair_with_spare :
    ∃ v : Profile, ∀ u w : Bag → ℝ, ∃ A : Slot → Bag, (∀ g, ∃! s, g ∈ A s) ∧
      seats (fun i => if i = 2 then w else u) A ∧ ¬ seats v A := by
  refine ⟨rows,?_⟩
  intro u w
  by_contra no
  refine contradiction_for ⟨u ∘ bag,w ∘ bag,?_⟩
  intro t a b c a0 b0 c0 ab ac bc ha hb hc
  exact no ⟨board t,cover t,seat_pair u w t a b c a0 b0 c0 ab ac bc ha hb hc,no_seats t⟩

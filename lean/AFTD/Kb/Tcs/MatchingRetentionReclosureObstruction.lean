import AFTD.Prelude

/-!
# matching_retention_reclosure_obstruction

Topic: combinatorics   Node: 41a50159e174

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Fixed-top reclosure at rank two, experiments 92375 and 92379.

In the seven-site mask example all generators are nonempty, three wins cannot be packed, the full candidate list is empty and the rank-one count is 67. After any site deletion a top remains and every Boolean extension satisfying the fixed-top closure conditions has original rank-one count plus promotions at least 34.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 2600000
namespace Retain.FrozenBits

def edges : List ℕ := [13,40,18,36,28,67,80,98,49,78]
def cube : ℕ := (1 <<< 128) - 1
def low (i : ℕ) : ℕ := cube / ((1 <<< (1 <<< i)) + 1)
def cone (e : ℕ) : ℕ :=
  (List.range 7).foldl (fun a i =>
    if e.testBit i then a &&& (low i <<< (1 <<< i)) else a) cube
def rev (x : ℕ) : ℕ :=
  (List.range 7).foldl (fun a i =>
    ((a &&& low i) <<< (1 <<< i)) ||| ((a >>> (1 <<< i)) &&& low i)) x
def pop (x : ℕ) : ℕ :=
  (List.range 7).foldl (fun a i =>
    (a &&& low i) + ((a >>> (1 <<< i)) &&& low i)) x
def prod (a : ℕ) : ℕ := edges.foldl (fun t e => t ||| ((a <<< e) &&& cone e)) 0
def wins : ℕ := edges.foldl (fun a e => a ||| cone e) 0
def tops : ℕ := prod wins
def cap (d : ℕ) : ℕ := rev (cone d)
/-- Restrict to the subcube avoiding mask d. -/
def dual (d a : ℕ) : ℕ := cap d ^^^ (rev (a &&& cap d) >>> d)
def allowed (d : ℕ) : ℕ := dual d (prod (dual d tops)) &&& (cube ^^^ wins)
def middle (d : ℕ) : ℕ := pop (wins &&& cap d) - pop (tops &&& cap d)
def masks (d : ℕ) : List ℕ := (List.range 128).filter (cap d).testBit
def clash (x y : ℕ) : Bool := x &&& y == 0 && !(tops.testBit (x ||| y))
def candidates (d : ℕ) : List ℕ :=
  (masks d).filter fun x => !wins.testBit x &&
    (edges.all fun e => d &&& e != 0 || !clash x e)

/-- The extension introduces no new top using one of the old edges.
Every remaining loser fails to extend without creating a top. -/
def fixed (d : ℕ) (g : ℕ → Bool) : Prop :=
  (∀ x ∈ masks d, wins.testBit x = true → g x = true) ∧
  (∀ x ∈ masks d, g x = true → ∀ e ∈ edges, d &&& e = 0 → clash x e = false) ∧
  ∀ x ∈ masks d, g x = false → ∃ y ∈ masks d, g y = true ∧ clash x y = true
def promoted (d : ℕ) (g : ℕ → Bool) : List ℕ :=
  (masks d).filter fun x => !wins.testBit x && g x
def dominates (d : ℕ) (s : List ℕ) : Prop :=
  ∀ x ∈ candidates d, x ∈ s ∨ ∃ y ∈ s, clash x y = true
instance (d : ℕ) (s : List ℕ) : Decidable (dominates d s) := by
  unfold dominates
  infer_instance

def test (d : ℕ) : Prop :=
  tops &&& cap d ≠ 0 ∧
  (∀ x ∈ candidates d, ∀ y ∈ masks d, wins.testBit y = true → clash x y = false) ∧
  ∀ s ∈ (candidates d).sublists, dominates d s → 34 ≤ middle d + s.length
instance (d : ℕ) : Decidable (test d) := by unfold test; infer_instance

lemma get_bound (d : ℕ) (t : test d) (g : ℕ → Bool) (h : fixed d g) :
    34 ≤ middle d + (promoted d g).length := by
  have eq : promoted d g = (candidates d).filter g := by
    unfold promoted candidates
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases b : g x = true
    · have k : (edges.all fun e => d &&& e != 0 || !clash x e) = true := by
        rw [List.all_eq_true]
        intro e he
        by_cases v : d &&& e = 0
        · simp [h.2.1 x hx b e he v]
        · simp [v]
      simp [b,k]
    · simp [Bool.eq_false_iff.mpr b]
  apply t.2.2
  · rw [eq, List.mem_sublists]
    exact List.filter_sublist
  intro x hx
  have xm := (List.mem_filter.mp hx).1
  by_cases b : g x = true
  · left
    rw [eq]
    exact List.mem_filter.mpr ⟨hx,b⟩
  obtain ⟨y,ym,gy,cy⟩ := h.2.2 x xm (Bool.eq_false_iff.mpr b)
  have w : wins.testBit y = false := by
    apply Bool.eq_false_iff.mpr
    intro a
    exact Bool.false_ne_true ((t.2.1 _ hx _ ym a).symm.trans cy)
  exact Or.inr ⟨y,List.mem_filter.mpr ⟨ym,by simp [w,gy]⟩,cy⟩
end Retain.FrozenBits

open Retain.FrozenBits in
/-- In the seven-site mask example all generators are nonempty, three wins cannot be packed, the full candidate list is empty and the rank-one count is 67. After any site deletion a top remains and every Boolean extension satisfying the fixed-top closure conditions has original rank-one count plus promotions at least 34. -/
theorem matching_retention_reclosure_obstruction :
    (∀ x ∈ edges, 0 < x ∧ x < 128) ∧ prod tops = 0 ∧
    candidates 0 = [] ∧ middle 0 = 67 ∧
    ∀ i : Fin 7, let d := 1 <<< i.val
      tops &&& cap d ≠ 0 ∧ ∀ g, fixed d g → 34 ≤ middle d + (promoted d g).length := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  have t : test (1 <<< i.val) := by fin_cases i <;> decide +kernel
  exact ⟨t.1,get_bound _ t⟩

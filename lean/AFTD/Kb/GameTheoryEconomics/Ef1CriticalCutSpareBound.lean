import AFTD.Prelude

/-!
# ef1_critical_cut_spare_bound

Topic: fair_division   Node: ea3a057eae57

Provenance: helper lemma. Limitation of the adjacent cuts approach to OP-4560 extending ef1_common_cut_secretive. Experiments 82694, 82737, 82740 with two rows and three extras motivated this general local obstruction. Only allocations at the fixed switch and deletions outside the bases are tested.

Fix k A slots and k B slots for k positive. Each slot has at most one moving item, and there are k such items in total. Each also holds any number of spares. Give an A slot value 1 if it has only a moving item beyond its base and 3 otherwise. Give a B slot value 2 if it has a moving item or no spares, and 0 otherwise. If every B slot accepts every A slot with one deletion total of a moving item or spare, there are at most k spares.
-/

namespace EfCutLimit

/-- The flag records a moving item and the count records spare items. -/
def vA (x : Bool) (c : ℕ) : ℕ := if x = true ∧ c = 0 then 1 else 3
def vB (x : Bool) (c : ℕ) : ℕ := if x = true ∨ c = 0 then 2 else 0

/-- The B slot accepts the A slot directly or after deleting a single
moving item or spare from one of the two slots. -/
def Pass (x : Bool) (c : ℕ) (y : Bool) (d : ℕ) : Prop :=
  vA y d ≤ vB x c ∨
  (x = true ∧ vA y d ≤ vB false c) ∨
  (0 < c ∧ vA y d ≤ vB x (c-1)) ∨
  (y = true ∧ vA false d ≤ vB x c) ∨
  (0 < d ∧ vA y (d-1) ≤ vB x c)

/-- A must have a moving item. When B lacks one, the two slots
together can hold at most one spare. -/
lemma Pass.bound {x y : Bool} {c d : ℕ} (h : Pass x c y d) :
    y = true ∧ (x = false → c + d ≤ 1) := by
  cases x <;> cases y <;> simp [Pass,vA,vB] at h ⊢ <;>
    (try split_ifs at h) <;> omega

end EfCutLimit

open Finset EfCutLimit in
theorem ef1_critical_cut_spare_bound {k : ℕ} (hk : 0 < k)
    (x y : Fin k → Bool) (c d : Fin k → ℕ)
    (total : (univ.filter fun i => x i).card + (univ.filter fun i => y i).card = k)
    (h : ∀ i j, Pass (x i) (c i) (y j) (d j)) :
    (∑ i, c i) + (∑ i, d i) ≤ k := by
  have allA (j : Fin k) : y j = true := (h ⟨0,hk⟩ j).bound.1
  have full : (univ.filter fun i => y i) = univ := by
    ext i
    simp [allA]
  rw [full,card_univ,Fintype.card_fin] at total
  have noneB : (univ.filter fun i => x i).card = 0 := by omega
  have off (i : Fin k) : x i = false := by
    cases e : x i
    · rfl
    exact ((card_filter_eq_zero_iff.mp noneB i (mem_univ i)) e).elim
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℕ) := sum_le_sum fun i _ => (h i i).bound.2 (off i)
    _ = k := by simp

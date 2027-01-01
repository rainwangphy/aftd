import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# efc_cheapest_pair_strict_cycle

Topic: fair_division   Node: c1f7e41669e1

Provenance: original. Related work: OP-4563, IN-3510, related to arXiv:2610.14994. Finite calculation used to disprove termination of a proposed update for the residual test. Experiments 93716 to 93729. Here opt takes the maximum over six permutations and block i is the pair with indices 2i,2i+1.

There exists a family v of three monotone natural-valued functions on sets of seven goods, all zero on the empty set. For every index i modulo three, let A, B and C be the blocks at i, i+1 and i+2 in the list {0,1}, {2,3}, {4,5}. Put T equal to C together with good 6. Score each set S in row j by v(j−i,S) using indices modulo three. For these scores the maximum welfare over assignments of A,B,A is 18 and that of A,B,B is 22. Assigning A,B,T to rows 0,1,2 respectively gives 39, and each of the other five assignments gives strictly less. Row 0 strictly prefers each singleton in T to A. For every two distinct goods x,y in the union of A and T, the maximum welfare assigning B,{x},{y} to distinct rows is at most 15 and equals 15 if and only if {x,y} equals C.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace StrictRepair
abbrev Scores := Fin 3 → ℕ
def opt (a b d : Scores) : ℕ :=
  max (max (a 0 + b 1 + d 2) (a 0 + b 2 + d 1))
    (max (max (a 1 + b 0 + d 2) (a 1 + b 2 + d 0))
      (max (a 2 + b 0 + d 1) (a 2 + b 1 + d 0)))
def block (i : Fin 3) : Finset (Fin 7) :=
  ![{0,1},{2,3},{4,5}] i
def sums (j : Fin 3) (S : Finset (Fin 7)) : ℕ :=
  if insert 6 (block (1-j)) ⊆ S then 30 else
  if block (2-j) ⊆ S then 9 else
  if ¬ Disjoint (block (1-j)) S then 4 else
  if ¬ Disjoint (block (2-j)) S then 2 else
  if 6 ∈ S then 1 else 0
lemma inc (j : Fin 3) : Monotone (sums j) := by
  intro S T h
  have a : insert 6 (block (1-j)) ⊆ S → insert 6 (block (1-j)) ⊆ T := fun u => u.trans h
  have b : block (2-j) ⊆ S → block (2-j) ⊆ T := fun u => u.trans h
  have d (k : Fin 3) : Disjoint (block k) T → Disjoint (block k) S := fun u => u.mono_right h
  have l : 6 ∈ S → 6 ∈ T := fun u => h u
  unfold sums
  split_ifs <;> first | omega | grind
end StrictRepair

open StrictRepair in
/-- There exists a family v of three monotone natural-valued functions on sets of seven goods, all zero on the empty set. For every index i modulo three, let A, B and C be the blocks at i, i+1 and i+2 in the list {0,1}, {2,3}, {4,5}. Put T equal to C together with good 6. Score each set S in row j by v(j−i,S) using indices modulo three. For these scores the maximum welfare over assignments of A,B,A is 18 and that of A,B,B is 22. Assigning A,B,T to rows 0,1,2 respectively gives 39, and each of the other five assignments gives strictly less. Row 0 strictly prefers each singleton in T to A. For every two distinct goods x,y in the union of A and T, the maximum welfare assigning B,{x},{y} to distinct rows is at most 15 and equals 15 if and only if {x,y} equals C. -/
theorem efc_cheapest_pair_strict_cycle :
    ∃ v : Fin 3 → Finset (Fin 7) → ℕ, (∀ j, v j ∅ = 0 ∧ Monotone (v j)) ∧
      ∀ i : Fin 3,
        let A := block i
        let B := block (i+1)
        let C := block (i+2)
        let T := insert 6 C
        let w := fun S j => v (j-i) S
        let a := w A
        let b := w B
        let d := w T
        opt a b a = 18 ∧ opt a b b = 22 ∧
        a 0 + b 1 + d 2 = 39 ∧
        a 0 + b 2 + d 1 < 39 ∧ a 1 + b 0 + d 2 < 39 ∧
        a 1 + b 2 + d 0 < 39 ∧ a 2 + b 0 + d 1 < 39 ∧
        a 2 + b 1 + d 0 < 39 ∧
        (∀ x ∈ T, a 0 < w {x} 0) ∧
        ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, x ≠ y →
          opt b (w {x}) (w {y}) ≤ 15 ∧
          (opt b (w {x}) (w {y}) = 15 ↔ ({x,y} : Finset (Fin 7)) = C) := by
  refine ⟨sums,fun j => ⟨?_,inc j⟩,?_⟩
  · fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

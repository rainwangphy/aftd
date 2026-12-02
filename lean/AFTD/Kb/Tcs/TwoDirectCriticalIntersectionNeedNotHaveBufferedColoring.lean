import AFTD.Prelude

/-!
# two_direct_critical_intersection_need_not_have_buffered_coloring

Topic: graphs   Node: 445f44cc15aa

Provenance: helper lemma.

An explicit tight terminal system has two crossing critical pinning subsets whose near-tight intersection has no nontrivial coloring with one unit of error budget at each endpoint, although the full system has a valid cut.
-/

open Finset
open scoped Classical

def op2092CriticalRows : Fin 4 → Finset (Fin 6)
  | 0 => {0,1,2,3,5}
  | 1 => {0,1,4}
  | 2 => {0,1,2,3,4}
  | 3 => {2,3,5}
def op2092CriticalErr (c : Bool) (n x : ℕ) : ℕ := if c then n-x else x
def op2092CriticalCross (a b : Bool) : ℕ := if a=b then 0 else 1

def op2092CriticalValid (a b c d : Bool) (x y : Fin 3) (z w : Fin 2) : Prop :=
  op2092CriticalErr a 2 x + op2092CriticalErr a 2 y + op2092CriticalErr a 1 w + op2092CriticalCross a b ≤ 2 ∧
  op2092CriticalErr b 2 x + op2092CriticalErr b 1 z + op2092CriticalCross b a ≤ 2 ∧
  op2092CriticalErr c 2 x + op2092CriticalErr c 2 y + op2092CriticalErr c 1 z + op2092CriticalCross c d ≤ 2 ∧
  op2092CriticalErr d 2 y + op2092CriticalErr d 1 w + op2092CriticalCross d c ≤ 2

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_critical_intersection_need_not_have_buffered_coloring :
(∀ S : Finset (Fin 4), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092CriticalRows i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092CriticalRows).card + 15 * (S.card-1)) ∧
  (3 * (∑ i : Fin 4, (op2092CriticalRows i).card) + 14 + 1 =
    3 * (Finset.univ.biUnion op2092CriticalRows).card + 15 * (4 - 1)) ∧
  ((∑ i ∈ ({0,1,2} : Finset (Fin 4)), (op2092CriticalRows i).card) + 3 =
    (({0,1,2} : Finset (Fin 4)).biUnion op2092CriticalRows).card + 5 * (3-1)) ∧
  ((∑ i ∈ ({0,2,3} : Finset (Fin 4)), (op2092CriticalRows i).card) + 3 =
    (({0,2,3} : Finset (Fin 4)).biUnion op2092CriticalRows).card + 5 * (3-1)) ∧
  ((∑ i ∈ ({0,2} : Finset (Fin 4)), (op2092CriticalRows i).card) + 1 =
    (({0,2} : Finset (Fin 4)).biUnion op2092CriticalRows).card + 5 * (2-1)) ∧
  (∀ a c : Bool, ∀ x y : Fin 3, a ≠ c →
    ¬ (op2092CriticalErr a 2 x + op2092CriticalErr a 2 y ≤ 1 ∧
       op2092CriticalErr c 2 x + op2092CriticalErr c 2 y ≤ 1)) ∧
  op2092CriticalValid false true false false 1 0 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a c x y ne bad
    have hx := x.isLt; have hy := y.isLt
    cases a <;> cases c <;> simp_all [op2092CriticalErr] <;> omega
  · norm_num [op2092CriticalValid, op2092CriticalErr, op2092CriticalCross]

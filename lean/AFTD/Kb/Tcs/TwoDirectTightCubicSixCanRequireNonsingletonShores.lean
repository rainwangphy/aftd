import AFTD.Prelude

/-!
# two_direct_tight_cubic_six_can_require_nonsingleton_shores

Topic: graphs   Node: 6f9cc6ad16b2

Provenance: helper lemma.

An explicit tight terminal system on six centers, with all leaves incident to exactly three centers, has a valid cut but no cut whose red shore is a singleton.
-/

open Finset
open scoped Classical

def op2092CubicSixErr (R : Finset (Fin 6)) (i : Fin 6) (n x : ℕ) : ℕ := if i ∈ R then n-x else x
def op2092CubicSixPen (R : Finset (Fin 6)) (i a b : Fin 6) : ℕ :=
  if (i=a ∨ i=b) ∧ ¬(a ∈ R ↔ b ∈ R) then 1 else 0

def op2092CubicSixValid (R : Finset (Fin 6)) (x : Fin 2) (y : Fin 5) (z w : Fin 3) (q : Fin 2) : Prop :=
  op2092CubicSixErr R 0 1 x + op2092CubicSixErr R 0 4 y + op2092CubicSixPen R 0 0 1 ≤ 2 ∧
  op2092CubicSixErr R 1 2 z + op2092CubicSixErr R 1 2 w + op2092CubicSixPen R 1 0 1 ≤ 2 ∧
  op2092CubicSixErr R 2 1 x + op2092CubicSixErr R 2 2 z + op2092CubicSixErr R 2 1 q + op2092CubicSixPen R 2 2 3 ≤ 2 ∧
  op2092CubicSixErr R 3 4 y + op2092CubicSixPen R 3 2 3 ≤ 2 ∧
  op2092CubicSixErr R 4 1 x + op2092CubicSixErr R 4 2 z + op2092CubicSixErr R 4 2 w + op2092CubicSixErr R 4 1 q ≤ 2 ∧
  op2092CubicSixErr R 5 4 y + op2092CubicSixErr R 5 2 w + op2092CubicSixErr R 5 1 q ≤ 2

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_tight_cubic_six_can_require_nonsingleton_shores :
  (∀ S : Finset (Fin 6), 2 ≤ S.card →
      3 * (((S ∩ {0,2,4}).card - 1) + 4*((S ∩ {0,3,5}).card - 1) +
           2*((S ∩ {1,2,4}).card - 1) + 2*((S ∩ {1,4,5}).card - 1) +
           ((S ∩ {2,4,5}).card - 1)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 20 + 14 + 1 = 15 * (6 - 1)) ∧
  (∀ (i : Fin 6) (x : Fin 2) (y : Fin 5) (z w : Fin 3) (q : Fin 2),
      ¬ op2092CubicSixValid {i} x y z w q) ∧
  op2092CubicSixValid {2,3} 0 2 2 0 0 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · decide
  · intro i x y z w q good
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have hw := w.isLt; have hq := q.isLt
    fin_cases i <;> norm_num [op2092CubicSixValid, op2092CubicSixErr, op2092CubicSixPen, Fin.ext_iff] at good <;> omega
  · norm_num [op2092CubicSixValid, op2092CubicSixErr, op2092CubicSixPen, Fin.ext_iff]

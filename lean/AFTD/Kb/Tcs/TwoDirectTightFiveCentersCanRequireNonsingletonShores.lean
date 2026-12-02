import AFTD.Prelude

/-!
# two_direct_tight_five_centers_can_require_nonsingleton_shores

Topic: graphs   Node: 0d453d9fbc20

Provenance: helper lemma.

Explicit tight terminal five-center systems with adjacent and disjoint direct edges both have valid cuts but no cut isolating one center, even after either shore is relabeled as red.
-/

open Finset
open scoped Classical

def op2092FiveErr (R : Finset (Fin 5)) (i : Fin 5) (n x : ℕ) : ℕ :=
  if i ∈ R then n-x else x

def op2092FivePen (R : Finset (Fin 5)) (i a b : Fin 5) : ℕ :=
  if (i=a ∨ i=b) ∧ ¬(a ∈ R ↔ b ∈ R) then 1 else 0

def op2092FiveAdjacent (R : Finset (Fin 5)) (x : Fin 3) (y : Fin 2) (z : Fin 5)
    (w q : Fin 3) (r : Fin 2) : Prop :=
  op2092FiveErr R 0 2 x + op2092FiveErr R 0 2 q + op2092FivePen R 0 0 1 ≤ 2 ∧
  op2092FiveErr R 1 1 y + op2092FiveErr R 1 2 q + op2092FiveErr R 1 1 r + op2092FivePen R 1 0 1 + op2092FivePen R 1 1 2 ≤ 2 ∧
  op2092FiveErr R 2 1 y + op2092FiveErr R 2 4 z + op2092FivePen R 2 1 2 ≤ 2 ∧
  op2092FiveErr R 3 2 x + op2092FiveErr R 3 2 w + op2092FiveErr R 3 2 q + op2092FiveErr R 3 1 r ≤ 2 ∧
  op2092FiveErr R 4 4 z + op2092FiveErr R 4 2 w + op2092FiveErr R 4 1 r ≤ 2

def op2092FiveDisjoint (R : Finset (Fin 5)) (x : Fin 4) (y : Fin 2) (z : Fin 5)
    (w q : Fin 2) (r : Fin 4) (s : Fin 2) : Prop :=
  op2092FiveErr R 0 3 x + op2092FiveErr R 0 1 s + op2092FivePen R 0 0 1 ≤ 2 ∧
  op2092FiveErr R 1 1 y + op2092FiveErr R 1 4 z + op2092FiveErr R 1 1 w + op2092FivePen R 1 0 1 ≤ 2 ∧
  op2092FiveErr R 2 1 y + op2092FiveErr R 2 1 q + op2092FiveErr R 2 3 r + op2092FiveErr R 2 1 s + op2092FivePen R 2 2 3 ≤ 2 ∧
  op2092FiveErr R 3 4 z + op2092FiveErr R 3 1 q + op2092FivePen R 3 2 3 ≤ 2 ∧
  op2092FiveErr R 4 3 x + op2092FiveErr R 4 1 w + op2092FiveErr R 4 3 r + op2092FiveErr R 4 1 s ≤ 2


set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_tight_five_centers_can_require_nonsingleton_shores :
  (∀ S : Finset (Fin 5), 2 ≤ S.card →
      3 * (2 * (if 0 ∈ S ∧ 3 ∈ S then 1 else 0) +
           (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) +
           4 * (if 2 ∈ S ∧ 4 ∈ S then 1 else 0) +
           2 * (if 3 ∈ S ∧ 4 ∈ S then 1 else 0) +
           2 * ((S ∩ {0,1,3}).card - 1) + ((S ∩ {1,3,4}).card - 1)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (∀ S : Finset (Fin 5), 2 ≤ S.card →
      3 * (3 * (if 0 ∈ S ∧ 4 ∈ S then 1 else 0) +
           (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) +
           4 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0) +
           (if 1 ∈ S ∧ 4 ∈ S then 1 else 0) +
           (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) +
           3 * (if 2 ∈ S ∧ 4 ∈ S then 1 else 0) + ((S ∩ {0,2,4}).card - 1)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 15 + 14 + 1 = 15 * (5 - 1)) ∧
  (∀ (i : Fin 5) (x : Fin 3) (y : Fin 2) (z : Fin 5) (w q : Fin 3) (r : Fin 2),
      ¬ op2092FiveAdjacent {i} x y z w q r) ∧
  (∀ (i : Fin 5) (x : Fin 4) (y : Fin 2) (z : Fin 5) (w q : Fin 2) (r : Fin 4) (s : Fin 2),
      ¬ op2092FiveDisjoint {i} x y z w q r s) ∧
  op2092FiveAdjacent {0,1} 0 1 0 0 2 0 ∧
  op2092FiveDisjoint {1,3} 0 0 4 1 0 0 0 := by
  refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro i x y z w q r good
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have hw := w.isLt; have hq := q.isLt; have hr := r.isLt
    fin_cases i <;> norm_num [op2092FiveAdjacent, op2092FiveErr, op2092FivePen, Fin.ext_iff] at good <;> omega
  · intro i x y z w q r s good
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have hw := w.isLt; have hq := q.isLt; have hr := r.isLt; have hs := s.isLt
    fin_cases i <;> norm_num [op2092FiveDisjoint, op2092FiveErr, op2092FivePen, Fin.ext_iff] at good <;> omega
  · norm_num [op2092FiveAdjacent, op2092FiveErr, op2092FivePen, Fin.ext_iff]
  · norm_num [op2092FiveDisjoint, op2092FiveErr, op2092FivePen, Fin.ext_iff]

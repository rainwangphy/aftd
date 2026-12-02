import AFTD.Prelude

/-!
# two_direct_critical_singleton_low_overlap_branch_exists

Topic: graphs   Node: 864dab4ec098

Provenance: helper lemma.

An explicit rank-three tight terminal system has two critical subsets meeting in one center, each direct edge has at most one shared leaf, and an explicit nontrivial cut is valid.
-/

open Finset
open scoped Classical

def op2092LowRows : Fin 5 → Finset (Fin 14)
  | 0 => {0,1,2}
  | 1 => {3,4,5,6,7,8,9}
  | 2 => {3,10,11,12,13}
  | 3 => {0,1,2,4,5,6,7,13}
  | 4 => {8,9,10,11,12,13}
def op2092LowErrors (i : Fin 5) : ℕ :=
  ((op2092LowRows i).filter (fun l => ¬(l ∈ ({0,1} : Finset (Fin 14)) ↔ i = 0))).card

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem two_direct_critical_singleton_low_overlap_branch_exists :
(∀ l : Fin 14, ((Finset.univ : Finset (Fin 5)).filter (fun i => l ∈ op2092LowRows i)).card ≤ 3) ∧
  (∀ S : Finset (Fin 5), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092LowRows i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092LowRows).card + 15 * (S.card-1)) ∧
  ((∑ i : Fin 5, (op2092LowRows i).card) + 5 =
    (Finset.univ.biUnion op2092LowRows).card + 5 * (5-1)) ∧
  ((∑ i ∈ ({0,1,3} : Finset (Fin 5)), (op2092LowRows i).card) + 3 =
    (({0,1,3} : Finset (Fin 5)).biUnion op2092LowRows).card + 5 * (3-1)) ∧
  ((∑ i ∈ ({1,2,4} : Finset (Fin 5)), (op2092LowRows i).card) + 3 =
    (({1,2,4} : Finset (Fin 5)).biUnion op2092LowRows).card + 5 * (3-1)) ∧
  (({0,1,3} : Finset (Fin 5)) ∩ {1,2,4} = {1}) ∧
  ((op2092LowRows 0 ∩ op2092LowRows 1).card ≤ 1) ∧
  ((op2092LowRows 1 ∩ op2092LowRows 2).card ≤ 1) ∧
  (∀ i : Fin 5, op2092LowErrors i + (if i=0 ∨ i=1 then 1 else 0) ≤ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
